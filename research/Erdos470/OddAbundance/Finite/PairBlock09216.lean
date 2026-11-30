module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p37761001 : Nat.Prime 37761001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 3), (41, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p307 .nil))))) (by decide +kernel)
private theorem p1359396037 : Nat.Prime 1359396037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (37761001, 1)]) (.cons p2 (.cons p3 (.cons p37761001 .nil))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p11579 : Nat.Prime 11579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p1359397759 : Nat.Prime 1359397759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1151, 1), (11579, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1151 (.cons p11579 .nil))))) (by decide +kernel)
private theorem row9216 : Covered 9216 9217 :=
  one (certified_pair (j:=9216) (d:=861) p1359396037 p1359397759 (by decide +kernel))
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p1343569 : Nat.Prime 1343569 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (23, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1217 .nil)))) (by decide +kernel)
private theorem p1359691829 : Nat.Prime 1359691829 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (1343569, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1343569 .nil)))) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p29021 : Nat.Prime 29021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p1451 .nil))) (by decide +kernel)
private theorem p52295843 : Nat.Prime 52295843 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (53, 1), (29021, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p29021 .nil)))) (by decide +kernel)
private theorem p1359691919 : Nat.Prime 1359691919 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (52295843, 1)]) (.cons p2 (.cons p13 (.cons p52295843 .nil))) (by decide +kernel)
private theorem row9217 : Covered 9217 9218 :=
  one (certified_pair (j:=9217) (d:=45) p1359691829 p1359691919 (by decide +kernel))
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p15813797 : Nat.Prime 15813797 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (131, 1), (293, 1)]) (.cons p2 (.cons p103 (.cons p131 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1359986543 : Nat.Prime 1359986543 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (15813797, 1)]) (.cons p2 (.cons p43 (.cons p15813797 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p1359987221 : Nat.Prime 1359987221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (101, 1), (16421, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p101 (.cons p16421 .nil))))) (by decide +kernel)
private theorem row9218 : Covered 9218 9219 :=
  one (certified_pair (j:=9218) (d:=339) p1359986543 p1359987221 (by decide +kernel))
private theorem p5667841 : Nat.Prime 5667841 :=
  certified_prime (a:=23) (f:=[(2, 10), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1360281841 : Nat.Prime 1360281841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (5667841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5667841 .nil)))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1360282003 : Nat.Prime 1360282003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (307, 1), (443, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p443 (.cons p1667 .nil))))) (by decide +kernel)
private theorem row9219 : Covered 9219 9220 :=
  one (certified_pair (j:=9219) (d:=81) p1360281841 p1360282003 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p44123 : Nat.Prime 44123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1697, 1)]) (.cons p2 (.cons p13 (.cons p1697 .nil))) (by decide +kernel)
private theorem p1360576829 : Nat.Prime 1360576829 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (593, 1), (44123, 1)]) (.cons p2 (.cons p13 (.cons p593 (.cons p44123 .nil)))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1790233 : Nat.Prime 1790233 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (97, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p769 .nil)))) (by decide +kernel)
private theorem p17902331 : Nat.Prime 17902331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1790233, 1)]) (.cons p2 (.cons p5 (.cons p1790233 .nil))) (by decide +kernel)
private theorem p680288579 : Nat.Prime 680288579 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (17902331, 1)]) (.cons p2 (.cons p19 (.cons p17902331 .nil))) (by decide +kernel)
private theorem p1360577159 : Nat.Prime 1360577159 :=
  certified_prime (a:=7) (f:=[(2, 1), (680288579, 1)]) (.cons p2 (.cons p680288579 .nil)) (by decide +kernel)
private theorem row9220 : Covered 9220 9221 :=
  one (certified_pair (j:=9220) (d:=165) p1360576829 p1360577159 (by decide +kernel))
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p9321041 : Nat.Prime 9321041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p47 (.cons p67 .nil))))) (by decide +kernel)
private theorem p1360871987 : Nat.Prime 1360871987 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (9321041, 1)]) (.cons p2 (.cons p73 (.cons p9321041 .nil))) (by decide +kernel)
private theorem p9127 : Nat.Prime 9127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p1360872209 : Nat.Prime 1360872209 :=
  certified_prime (a:=3) (f:=[(2, 4), (9127, 1), (9319, 1)]) (.cons p2 (.cons p9127 (.cons p9319 .nil))) (by decide +kernel)
private theorem row9221 : Covered 9221 9222 :=
  one (certified_pair (j:=9221) (d:=111) p1360871987 p1360872209 (by decide +kernel))
private theorem p9803 : Nat.Prime 9803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p2607599 : Nat.Prime 2607599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (9803, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p9803 .nil)))) (by decide +kernel)
private theorem p1361166679 : Nat.Prime 1361166679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (29, 1), (2607599, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2607599 .nil)))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1435831 : Nat.Prime 1435831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p1361167789 : Nat.Prime 1361167789 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (79, 1), (1435831, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1435831 .nil)))) (by decide +kernel)
private theorem row9222 : Covered 9222 9223 :=
  one (certified_pair (j:=9222) (d:=555) p1361166679 p1361167789 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p33343 : Nat.Prime 33343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5557, 1)]) (.cons p2 (.cons p3 (.cons p5557 .nil))) (by decide +kernel)
private theorem p7735577 : Nat.Prime 7735577 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (33343, 1)]) (.cons p2 (.cons p29 (.cons p33343 .nil))) (by decide +kernel)
private theorem p1361461553 : Nat.Prime 1361461553 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (7735577, 1)]) (.cons p2 (.cons p11 (.cons p7735577 .nil))) (by decide +kernel)
private theorem p14407 : Nat.Prime 14407 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p777979 : Nat.Prime 777979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (14407, 1)]) (.cons p2 (.cons p3 (.cons p14407 .nil))) (by decide +kernel)
private theorem p1361463251 : Nat.Prime 1361463251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (777979, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p777979 .nil)))) (by decide +kernel)
private theorem row9223 : Covered 9223 9224 :=
  one (certified_pair (j:=9223) (d:=849) p1361461553 p1361463251 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p19543 : Nat.Prime 19543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p3257 .nil))) (by decide +kernel)
private theorem p2540591 : Nat.Prime 2540591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (19543, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19543 .nil)))) (by decide +kernel)
private theorem p1361756777 : Nat.Prime 1361756777 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (2540591, 1)]) (.cons p2 (.cons p67 (.cons p2540591 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p406981 : Nat.Prime 406981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p1361758427 : Nat.Prime 1361758427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1), (406981, 1)]) (.cons p2 (.cons p7 (.cons p239 (.cons p406981 .nil)))) (by decide +kernel)
private theorem row9224 : Covered 9224 9225 :=
  one (certified_pair (j:=9224) (d:=825) p1361756777 p1361758427 (by decide +kernel))
private theorem p18097 : Nat.Prime 18097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1362052609 : Nat.Prime 1362052609 :=
  certified_prime (a:=19) (f:=[(2, 9), (3, 1), (7, 2), (18097, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p18097 .nil)))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p14843 : Nat.Prime 14843 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (181, 1)]) (.cons p2 (.cons p41 (.cons p181 .nil))) (by decide +kernel)
private theorem p227008843 : Nat.Prime 227008843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2549, 1), (14843, 1)]) (.cons p2 (.cons p3 (.cons p2549 (.cons p14843 .nil)))) (by decide +kernel)
private theorem p1362053059 : Nat.Prime 1362053059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (227008843, 1)]) (.cons p2 (.cons p3 (.cons p227008843 .nil))) (by decide +kernel)
private theorem row9225 : Covered 9225 9226 :=
  one (certified_pair (j:=9225) (d:=225) p1362052609 p1362053059 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5724151 : Nat.Prime 5724151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1231 .nil))))) (by decide +kernel)
private theorem p1362347939 : Nat.Prime 1362347939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (5724151, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p5724151 .nil)))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2128669 : Nat.Prime 2128669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (179, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p991 .nil)))) (by decide +kernel)
private theorem p21286691 : Nat.Prime 21286691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2128669, 1)]) (.cons p2 (.cons p5 (.cons p2128669 .nil))) (by decide +kernel)
private theorem p42573383 : Nat.Prime 42573383 :=
  certified_prime (a:=5) (f:=[(2, 1), (21286691, 1)]) (.cons p2 (.cons p21286691 .nil)) (by decide +kernel)
private theorem p1362348257 : Nat.Prime 1362348257 :=
  certified_prime (a:=3) (f:=[(2, 5), (42573383, 1)]) (.cons p2 (.cons p42573383 .nil)) (by decide +kernel)
private theorem row9226 : Covered 9226 9227 :=
  one (certified_pair (j:=9226) (d:=159) p1362347939 p1362348257 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p80231 : Nat.Prime 80231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (71, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p113 .nil)))) (by decide +kernel)
private theorem p681321653 : Nat.Prime 681321653 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (193, 1), (80231, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p80231 .nil)))) (by decide +kernel)
private theorem p1362643307 : Nat.Prime 1362643307 :=
  certified_prime (a:=2) (f:=[(2, 1), (681321653, 1)]) (.cons p2 (.cons p681321653 .nil)) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p774229 : Nat.Prime 774229 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p709 .nil))))) (by decide +kernel)
private theorem p3096917 : Nat.Prime 3096917 :=
  certified_prime (a:=2) (f:=[(2, 2), (774229, 1)]) (.cons p2 (.cons p774229 .nil)) (by decide +kernel)
private theorem p1362643481 : Nat.Prime 1362643481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (3096917, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3096917 .nil)))) (by decide +kernel)
private theorem row9227 : Covered 9227 9228 :=
  one (certified_pair (j:=9227) (d:=87) p1362643307 p1362643481 (by decide +kernel))
private theorem p60737 : Nat.Prime 60737 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p10325291 : Nat.Prime 10325291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (60737, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p60737 .nil)))) (by decide +kernel)
private theorem p1362938413 : Nat.Prime 1362938413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (10325291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10325291 .nil)))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p409291 : Nat.Prime 409291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1949 .nil))))) (by decide +kernel)
private theorem p1362939031 : Nat.Prime 1362939031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (409291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p409291 .nil))))) (by decide +kernel)
private theorem row9228 : Covered 9228 9229 :=
  one (certified_pair (j:=9228) (d:=309) p1362938413 p1362939031 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1363233857 : Nat.Prime 1363233857 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (61, 1), (12041, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p12041 .nil)))) (by decide +kernel)
private theorem p96697 : Nat.Prime 96697 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1363234307 : Nat.Prime 1363234307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (53, 1), (96697, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p53 (.cons p96697 .nil))))) (by decide +kernel)
private theorem row9229 : Covered 9229 9230 :=
  one (certified_pair (j:=9229) (d:=225) p1363233857 p1363234307 (by decide +kernel))
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p2572697 : Nat.Prime 2572697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (6563, 1)]) (.cons p2 (.cons p7 (.cons p6563 .nil))) (by decide +kernel)
private theorem p1363529411 : Nat.Prime 1363529411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (2572697, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p2572697 .nil)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p21305149 : Nat.Prime 21305149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (17, 1), (181, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p181 (.cons p577 .nil))))) (by decide +kernel)
private theorem p1363529537 : Nat.Prime 1363529537 :=
  certified_prime (a:=3) (f:=[(2, 6), (21305149, 1)]) (.cons p2 (.cons p21305149 .nil)) (by decide +kernel)
private theorem row9230 : Covered 9230 9231 :=
  one (certified_pair (j:=9230) (d:=63) p1363529411 p1363529537 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p113652061 : Nat.Prime 113652061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (569, 1), (3329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 (.cons p3329 .nil))))) (by decide +kernel)
private theorem p1363824733 : Nat.Prime 1363824733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (113652061, 1)]) (.cons p2 (.cons p3 (.cons p113652061 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p83537 : Nat.Prime 83537 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (227, 1)]) (.cons p2 (.cons p23 (.cons p227 .nil))) (by decide +kernel)
private theorem p1363825063 : Nat.Prime 1363825063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (907, 1), (83537, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p83537 .nil)))) (by decide +kernel)
private theorem row9231 : Covered 9231 9232 :=
  one (certified_pair (j:=9231) (d:=165) p1363824733 p1363825063 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p22129 : Nat.Prime 22129 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p62005459 : Nat.Prime 62005459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1), (22129, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p22129 .nil)))) (by decide +kernel)
private theorem p1364120099 : Nat.Prime 1364120099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (62005459, 1)]) (.cons p2 (.cons p11 (.cons p62005459 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p14639 : Nat.Prime 14639 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (563, 1)]) (.cons p2 (.cons p13 (.cons p563 .nil))) (by decide +kernel)
private theorem p42628769 : Nat.Prime 42628769 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (14639, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p14639 .nil)))) (by decide +kernel)
private theorem p1364120609 : Nat.Prime 1364120609 :=
  certified_prime (a:=3) (f:=[(2, 5), (42628769, 1)]) (.cons p2 (.cons p42628769 .nil)) (by decide +kernel)
private theorem row9232 : Covered 9232 9233 :=
  one (certified_pair (j:=9232) (d:=255) p1364120099 p1364120609 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p841193 : Nat.Prime 841193 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 3), (79, 1)]) (.cons p2 (.cons p11 (.cons p79 .nil))) (by decide +kernel)
private theorem p1364415047 : Nat.Prime 1364415047 :=
  certified_prime (a:=5) (f:=[(2, 1), (811, 1), (841193, 1)]) (.cons p2 (.cons p811 (.cons p841193 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p348421 : Nat.Prime 348421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5807 .nil)))) (by decide +kernel)
private theorem p1364416637 : Nat.Prime 1364416637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1), (348421, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p348421 .nil)))) (by decide +kernel)
private theorem row9233 : Covered 9233 9234 :=
  one (certified_pair (j:=9233) (d:=795) p1364415047 p1364416637 (by decide +kernel))
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p691343 : Nat.Prime 691343 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (8431, 1)]) (.cons p2 (.cons p41 (.cons p8431 .nil))) (by decide +kernel)
private theorem p1364711083 : Nat.Prime 1364711083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (691343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p691343 .nil))))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p1364711641 : Nat.Prime 1364711641 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (43, 1), (73, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p73 (.cons p3623 .nil)))))) (by decide +kernel)
private theorem row9234 : Covered 9234 9235 :=
  one (certified_pair (j:=9234) (d:=279) p1364711083 p1364711641 (by decide +kernel))
private theorem p282493 : Nat.Prime 282493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p59 .nil))))) (by decide +kernel)
private theorem p682503089 : Nat.Prime 682503089 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1), (282493, 1)]) (.cons p2 (.cons p151 (.cons p282493 .nil))) (by decide +kernel)
private theorem p1365006179 : Nat.Prime 1365006179 :=
  certified_prime (a:=2) (f:=[(2, 1), (682503089, 1)]) (.cons p2 (.cons p682503089 .nil)) (by decide +kernel)
private theorem p11369 : Nat.Prime 11369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p42656489 : Nat.Prime 42656489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (67, 1), (11369, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p11369 .nil)))) (by decide +kernel)
private theorem p1365007649 : Nat.Prime 1365007649 :=
  certified_prime (a:=3) (f:=[(2, 5), (42656489, 1)]) (.cons p2 (.cons p42656489 .nil)) (by decide +kernel)
private theorem row9235 : Covered 9235 9236 :=
  one (certified_pair (j:=9235) (d:=735) p1365006179 p1365007649 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p1365302459 : Nat.Prime 1365302459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (157, 1), (193, 1), (1733, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p193 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p21277 : Nat.Prime 21277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p1365302537 : Nat.Prime 1365302537 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (617, 1), (21277, 1)]) (.cons p2 (.cons p13 (.cons p617 (.cons p21277 .nil)))) (by decide +kernel)
private theorem row9236 : Covered 9236 9237 :=
  one (certified_pair (j:=9236) (d:=39) p1365302459 p1365302537 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1365597991 : Nat.Prime 1365597991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (173, 1), (229, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p229 (.cons p383 .nil)))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p215939 : Nat.Prime 215939 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1069, 1)]) (.cons p2 (.cons p101 (.cons p1069 .nil))) (by decide +kernel)
private theorem p1365598237 : Nat.Prime 1365598237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (31, 1), (215939, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p215939 .nil))))) (by decide +kernel)
private theorem row9237 : Covered 9237 9238 :=
  one (certified_pair (j:=9237) (d:=123) p1365597991 p1365598237 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p414913 : Nat.Prime 414913 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p1365893597 : Nat.Prime 1365893597 :=
  certified_prime (a:=2) (f:=[(2, 2), (823, 1), (414913, 1)]) (.cons p2 (.cons p823 (.cons p414913 .nil))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p1365893927 : Nat.Prime 1365893927 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (41, 1), (443, 1), (1979, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p443 (.cons p1979 .nil))))) (by decide +kernel)
private theorem row9238 : Covered 9238 9239 :=
  one (certified_pair (j:=9238) (d:=165) p1365893597 p1365893927 (by decide +kernel))
private theorem p23581 : Nat.Prime 23581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p10045507 : Nat.Prime 10045507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (23581, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p23581 .nil)))) (by decide +kernel)
private theorem p1366188953 : Nat.Prime 1366188953 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (10045507, 1)]) (.cons p2 (.cons p17 (.cons p10045507 .nil))) (by decide +kernel)
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p3252833 : Nat.Prime 3252833 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (9241, 1)]) (.cons p2 (.cons p11 (.cons p9241 .nil))) (by decide +kernel)
private theorem p19516999 : Nat.Prime 19516999 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (3252833, 1)]) (.cons p2 (.cons p3 (.cons p3252833 .nil))) (by decide +kernel)
private theorem p1366189931 : Nat.Prime 1366189931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19516999, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19516999 .nil)))) (by decide +kernel)
private theorem row9239 : Covered 9239 9240 :=
  one (certified_pair (j:=9239) (d:=489) p1366188953 p1366189931 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p18978959 : Nat.Prime 18978959 :=
  certified_prime (a:=17) (f:=[(2, 1), (1051, 1), (9029, 1)]) (.cons p2 (.cons p1051 (.cons p9029 .nil))) (by decide +kernel)
private theorem p1366485049 : Nat.Prime 1366485049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (18978959, 1)]) (.cons p2 (.cons p3 (.cons p18978959 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1366485259 : Nat.Prime 1366485259 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (37, 1), (109, 1), (149, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p109 (.cons p149 (.cons p379 .nil)))))) (by decide +kernel)
private theorem row9240 : Covered 9240 9241 :=
  one (certified_pair (j:=9240) (d:=105) p1366485049 p1366485259 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p316531 : Nat.Prime 316531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (3517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3517 .nil)))) (by decide +kernel)
private theorem p1366780859 : Nat.Prime 1366780859 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (127, 1), (316531, 1)]) (.cons p2 (.cons p17 (.cons p127 (.cons p316531 .nil)))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p95339 : Nat.Prime 95339 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (653, 1)]) (.cons p2 (.cons p73 (.cons p653 .nil))) (by decide +kernel)
private theorem p1334747 : Nat.Prime 1334747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (95339, 1)]) (.cons p2 (.cons p7 (.cons p95339 .nil))) (by decide +kernel)
private theorem p170847617 : Nat.Prime 170847617 :=
  certified_prime (a:=3) (f:=[(2, 7), (1334747, 1)]) (.cons p2 (.cons p1334747 .nil)) (by decide +kernel)
private theorem p1366780937 : Nat.Prime 1366780937 :=
  certified_prime (a:=3) (f:=[(2, 3), (170847617, 1)]) (.cons p2 (.cons p170847617 .nil)) (by decide +kernel)
private theorem row9241 : Covered 9241 9242 :=
  one (certified_pair (j:=9241) (d:=39) p1366780859 p1366780937 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p677441 : Nat.Prime 677441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1367075939 : Nat.Prime 1367075939 :=
  certified_prime (a:=2) (f:=[(2, 1), (1009, 1), (677441, 1)]) (.cons p2 (.cons p1009 (.cons p677441 .nil))) (by decide +kernel)
private theorem p21191 : Nat.Prime 21191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p381439 : Nat.Prime 381439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (21191, 1)]) (.cons p2 (.cons p3 (.cons p21191 .nil))) (by decide +kernel)
private theorem p42721169 : Nat.Prime 42721169 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (381439, 1)]) (.cons p2 (.cons p7 (.cons p381439 .nil))) (by decide +kernel)
private theorem p1367077409 : Nat.Prime 1367077409 :=
  certified_prime (a:=3) (f:=[(2, 5), (42721169, 1)]) (.cons p2 (.cons p42721169 .nil)) (by decide +kernel)
private theorem row9242 : Covered 9242 9243 :=
  one (certified_pair (j:=9242) (d:=735) p1367075939 p1367077409 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p10391 : Nat.Prime 10391 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1039, 1)]) (.cons p2 (.cons p5 (.cons p1039 .nil))) (by decide +kernel)
private theorem p1367372473 : Nat.Prime 1367372473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5483, 1), (10391, 1)]) (.cons p2 (.cons p3 (.cons p5483 (.cons p10391 .nil)))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1367372491 : Nat.Prime 1367372491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (73, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p73 (.cons p1831 .nil))))))) (by decide +kernel)
private theorem row9243 : Covered 9243 9244 :=
  one (certified_pair (j:=9243) (d:=9) p1367372473 p1367372491 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p1367668091 : Nat.Prime 1367668091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (709, 1), (8387, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p709 (.cons p8387 .nil))))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p11633 : Nat.Prime 11633 :=
  certified_prime (a:=3) (f:=[(2, 4), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p170958569 : Nat.Prime 170958569 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (167, 1), (11633, 1)]) (.cons p2 (.cons p11 (.cons p167 (.cons p11633 .nil)))) (by decide +kernel)
private theorem p1367668553 : Nat.Prime 1367668553 :=
  certified_prime (a:=3) (f:=[(2, 3), (170958569, 1)]) (.cons p2 (.cons p170958569 .nil)) (by decide +kernel)
private theorem row9244 : Covered 9244 9245 :=
  one (certified_pair (j:=9244) (d:=231) p1367668091 p1367668553 (by decide +kernel))
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p341990969 : Nat.Prime 341990969 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (29, 2), (4621, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p4621 .nil)))) (by decide +kernel)
private theorem p683981939 : Nat.Prime 683981939 :=
  certified_prime (a:=2) (f:=[(2, 1), (341990969, 1)]) (.cons p2 (.cons p341990969 .nil)) (by decide +kernel)
private theorem p1367963879 : Nat.Prime 1367963879 :=
  certified_prime (a:=7) (f:=[(2, 1), (683981939, 1)]) (.cons p2 (.cons p683981939 .nil)) (by decide +kernel)
private theorem p1367964509 : Nat.Prime 1367964509 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (41, 1), (443, 1), (991, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p443 (.cons p991 .nil))))) (by decide +kernel)
private theorem row9245 : Covered 9245 9246 :=
  one (certified_pair (j:=9245) (d:=315) p1367963879 p1367964509 (by decide +kernel))
private theorem p71983 : Nat.Prime 71983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p287933 : Nat.Prime 287933 :=
  certified_prime (a:=2) (f:=[(2, 2), (71983, 1)]) (.cons p2 (.cons p71983 .nil)) (by decide +kernel)
private theorem p575867 : Nat.Prime 575867 :=
  certified_prime (a:=2) (f:=[(2, 1), (287933, 1)]) (.cons p2 (.cons p287933 .nil)) (by decide +kernel)
private theorem p1368259993 : Nat.Prime 1368259993 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (11, 1), (575867, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p575867 .nil)))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p9914929 : Nat.Prime 9914929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (67, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p3083 .nil)))) (by decide +kernel)
private theorem p1368260203 : Nat.Prime 1368260203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (9914929, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p9914929 .nil)))) (by decide +kernel)
private theorem row9246 : Covered 9246 9247 :=
  one (certified_pair (j:=9246) (d:=105) p1368259993 p1368260203 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p105517 : Nat.Prime 105517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (977, 1)]) (.cons p2 (.cons p3 (.cons p977 .nil))) (by decide +kernel)
private theorem p1368555491 : Nat.Prime 1368555491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1297, 1), (105517, 1)]) (.cons p2 (.cons p5 (.cons p1297 (.cons p105517 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p1368556577 : Nat.Prime 1368556577 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (467, 1), (5387, 1)]) (.cons p2 (.cons p17 (.cons p467 (.cons p5387 .nil)))) (by decide +kernel)
private theorem row9247 : Covered 9247 9248 :=
  one (certified_pair (j:=9247) (d:=543) p1368555491 p1368556577 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p1368851573 : Nat.Prime 1368851573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1), (311, 1), (599, 1)]) (.cons p2 (.cons p11 (.cons p167 (.cons p311 (.cons p599 .nil))))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p36493 : Nat.Prime 36493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3041, 1)]) (.cons p2 (.cons p3 (.cons p3041 .nil))) (by decide +kernel)
private theorem p1368852431 : Nat.Prime 1368852431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (31, 1), (36493, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p36493 .nil))))) (by decide +kernel)
private theorem row9248 : Covered 9248 9249 :=
  one (certified_pair (j:=9248) (d:=429) p1368851573 p1368852431 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p450971 : Nat.Prime 450971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (3469, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3469 .nil)))) (by decide +kernel)
private theorem p1369147957 : Nat.Prime 1369147957 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (450971, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p450971 .nil))))) (by decide +kernel)
private theorem p19841 : Nat.Prime 19841 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p1369148047 : Nat.Prime 1369148047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (53, 1), (19841, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p53 (.cons p19841 .nil)))))) (by decide +kernel)
private theorem row9249 : Covered 9249 9250 :=
  one (certified_pair (j:=9249) (d:=45) p1369147957 p1369148047 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1369443671 : Nat.Prime 1369443671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (17, 1), (79, 1), (2081, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p79 (.cons p2081 .nil)))))) (by decide +kernel)
private theorem p73721 : Nat.Prime 73721 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p442327 : Nat.Prime 442327 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (73721, 1)]) (.cons p2 (.cons p3 (.cons p73721 .nil))) (by decide +kernel)
private theorem p342361099 : Nat.Prime 342361099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (43, 1), (442327, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p442327 .nil)))) (by decide +kernel)
private theorem p1369444397 : Nat.Prime 1369444397 :=
  certified_prime (a:=2) (f:=[(2, 2), (342361099, 1)]) (.cons p2 (.cons p342361099 .nil)) (by decide +kernel)
private theorem row9250 : Covered 9250 9251 :=
  one (certified_pair (j:=9250) (d:=363) p1369443671 p1369444397 (by decide +kernel))
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p1369739543 : Nat.Prime 1369739543 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (4583, 1), (5153, 1)]) (.cons p2 (.cons p29 (.cons p4583 (.cons p5153 .nil)))) (by decide +kernel)
private theorem p448801 : Nat.Prime 448801 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1369740653 : Nat.Prime 1369740653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (109, 1), (448801, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p448801 .nil)))) (by decide +kernel)
private theorem row9251 : Covered 9251 9252 :=
  one (certified_pair (j:=9251) (d:=555) p1369739543 p1369740653 (by decide +kernel))
private theorem p234917 : Nat.Prime 234917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (281, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p281 .nil)))) (by decide +kernel)
private theorem p25371037 : Nat.Prime 25371037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (234917, 1)]) (.cons p2 (.cons p3 (.cons p234917 .nil))) (by decide +kernel)
private theorem p1370035999 : Nat.Prime 1370035999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (25371037, 1)]) (.cons p2 (.cons p3 (.cons p25371037 .nil))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p1370036389 : Nat.Prime 1370036389 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (2683, 1), (6079, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2683 (.cons p6079 .nil))))) (by decide +kernel)
private theorem row9252 : Covered 9252 9253 :=
  one (certified_pair (j:=9252) (d:=195) p1370035999 p1370036389 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p24281 : Nat.Prime 24281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p607 .nil))) (by decide +kernel)
private theorem p145687 : Nat.Prime 145687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (24281, 1)]) (.cons p2 (.cons p3 (.cons p24281 .nil))) (by decide +kernel)
private theorem p1370331923 : Nat.Prime 1370331923 :=
  certified_prime (a:=2) (f:=[(2, 1), (4703, 1), (145687, 1)]) (.cons p2 (.cons p4703 (.cons p145687 .nil))) (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p17129159 : Nat.Prime 17129159 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1), (5101, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p5101 .nil)))) (by decide +kernel)
private theorem p1370332721 : Nat.Prime 1370332721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17129159, 1)]) (.cons p2 (.cons p5 (.cons p17129159 .nil))) (by decide +kernel)
private theorem row9253 : Covered 9253 9254 :=
  one (certified_pair (j:=9253) (d:=399) p1370331923 p1370332721 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1370628227 : Nat.Prime 1370628227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (1951, 1), (2903, 1)]) (.cons p2 (.cons p11 (.cons p1951 (.cons p2903 .nil)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p1370628737 : Nat.Prime 1370628737 :=
  certified_prime (a:=3) (f:=[(2, 7), (1087, 1), (9851, 1)]) (.cons p2 (.cons p1087 (.cons p9851 .nil))) (by decide +kernel)
private theorem row9254 : Covered 9254 9255 :=
  one (certified_pair (j:=9254) (d:=255) p1370628227 p1370628737 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1370924671 : Nat.Prime 1370924671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (47, 1), (73, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 (.cons p73 (.cons p701 .nil))))))) (by decide +kernel)
private theorem p1370924677 : Nat.Prime 1370924677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (11, 4), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem row9255 : Covered 9255 9256 :=
  one (certified_pair (j:=9255) (d:=3) p1370924671 p1370924677 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p18521 : Nat.Prime 18521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p463 .nil))) (by decide +kernel)
private theorem p1371220757 : Nat.Prime 1371220757 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (223, 1), (18521, 1)]) (.cons p2 (.cons p83 (.cons p223 (.cons p18521 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p2709923 : Nat.Prime 2709923 :=
  certified_prime (a:=2) (f:=[(2, 1), (397, 1), (3413, 1)]) (.cons p2 (.cons p397 (.cons p3413 .nil))) (by decide +kernel)
private theorem p1371221039 : Nat.Prime 1371221039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (23, 1), (2709923, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p2709923 .nil)))) (by decide +kernel)
private theorem row9256 : Covered 9256 9257 :=
  one (certified_pair (j:=9256) (d:=141) p1371220757 p1371221039 (by decide +kernel))
private theorem p323471 : Nat.Prime 323471 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (4621, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4621 .nil)))) (by decide +kernel)
private theorem p68575853 : Nat.Prime 68575853 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (323471, 1)]) (.cons p2 (.cons p53 (.cons p323471 .nil))) (by decide +kernel)
private theorem p1371517061 : Nat.Prime 1371517061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (68575853, 1)]) (.cons p2 (.cons p5 (.cons p68575853 .nil))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p663209 : Nat.Prime 663209 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (911, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p911 .nil)))) (by decide +kernel)
private theorem p1326419 : Nat.Prime 1326419 :=
  certified_prime (a:=2) (f:=[(2, 1), (663209, 1)]) (.cons p2 (.cons p663209 .nil)) (by decide +kernel)
private theorem p1371517247 : Nat.Prime 1371517247 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (47, 1), (1326419, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p1326419 .nil)))) (by decide +kernel)
private theorem row9257 : Covered 9257 9258 :=
  one (certified_pair (j:=9257) (d:=93) p1371517061 p1371517247 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p725827 : Nat.Prime 725827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p883 .nil)))) (by decide +kernel)
private theorem p1371813031 : Nat.Prime 1371813031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (725827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p725827 .nil))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p114317821 : Nat.Prime 114317821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (53, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p53 (.cons p521 .nil)))))) (by decide +kernel)
private theorem p1371813853 : Nat.Prime 1371813853 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (114317821, 1)]) (.cons p2 (.cons p3 (.cons p114317821 .nil))) (by decide +kernel)
private theorem row9258 : Covered 9258 9259 :=
  one (certified_pair (j:=9258) (d:=411) p1371813031 p1371813853 (by decide +kernel))
private theorem p1372109441 : Nat.Prime 1372109441 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (13, 1), (17, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p89 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p9311 : Nat.Prime 9311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p353819 : Nat.Prime 353819 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (9311, 1)]) (.cons p2 (.cons p19 (.cons p9311 .nil))) (by decide +kernel)
private theorem p1372110083 : Nat.Prime 1372110083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (277, 1), (353819, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p353819 .nil)))) (by decide +kernel)
private theorem row9259 : Covered 9259 9260 :=
  one (certified_pair (j:=9259) (d:=321) p1372109441 p1372110083 (by decide +kernel))
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3147719 : Nat.Prime 3147719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (7753, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p7753 .nil)))) (by decide +kernel)
private theorem p686202743 : Nat.Prime 686202743 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (3147719, 1)]) (.cons p2 (.cons p109 (.cons p3147719 .nil))) (by decide +kernel)
private theorem p1372405487 : Nat.Prime 1372405487 :=
  certified_prime (a:=5) (f:=[(2, 1), (686202743, 1)]) (.cons p2 (.cons p686202743 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p191143 : Nat.Prime 191143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1372406741 : Nat.Prime 1372406741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (359, 1), (191143, 1)]) (.cons p2 (.cons p5 (.cons p359 (.cons p191143 .nil)))) (by decide +kernel)
private theorem row9260 : Covered 9260 9261 :=
  one (certified_pair (j:=9260) (d:=627) p1372405487 p1372406741 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p5866249 : Nat.Prime 5866249 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (61, 1), (4007, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p4007 .nil)))) (by decide +kernel)
private theorem p1372702267 : Nat.Prime 1372702267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (5866249, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5866249 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p3010313 : Nat.Prime 3010313 :=
  certified_prime (a:=3) (f:=[(2, 3), (571, 1), (659, 1)]) (.cons p2 (.cons p571 (.cons p659 .nil))) (by decide +kernel)
private theorem p1372702729 : Nat.Prime 1372702729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1), (3010313, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3010313 .nil)))) (by decide +kernel)
private theorem row9261 : Covered 9261 9262 :=
  one (certified_pair (j:=9261) (d:=231) p1372702267 p1372702729 (by decide +kernel))
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p42906209 : Nat.Prime 42906209 :=
  certified_prime (a:=3) (f:=[(2, 5), (137, 1), (9787, 1)]) (.cons p2 (.cons p137 (.cons p9787 .nil))) (by decide +kernel)
private theorem p1372998689 : Nat.Prime 1372998689 :=
  certified_prime (a:=3) (f:=[(2, 5), (42906209, 1)]) (.cons p2 (.cons p42906209 .nil)) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p244567 : Nat.Prime 244567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p647 .nil)))) (by decide +kernel)
private theorem p1372999139 : Nat.Prime 1372999139 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (401, 1), (244567, 1)]) (.cons p2 (.cons p7 (.cons p401 (.cons p244567 .nil)))) (by decide +kernel)
private theorem row9262 : Covered 9262 9263 :=
  one (certified_pair (j:=9262) (d:=225) p1372998689 p1372999139 (by decide +kernel))
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1373294621 : Nat.Prime 1373294621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (577, 1), (2017, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p577 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p503777 : Nat.Prime 503777 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1373296103 : Nat.Prime 1373296103 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (47, 1), (503777, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p503777 .nil)))) (by decide +kernel)
private theorem row9263 : Covered 9263 9264 :=
  one (certified_pair (j:=9263) (d:=741) p1373294621 p1373296103 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p49757 : Nat.Prime 49757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1777, 1)]) (.cons p2 (.cons p7 (.cons p1777 .nil))) (by decide +kernel)
private theorem p1373591743 : Nat.Prime 1373591743 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (43, 1), (107, 1), (49757, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p107 (.cons p49757 .nil))))) (by decide +kernel)
private theorem p3270457 : Nat.Prime 3270457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (7, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1373591941 : Nat.Prime 1373591941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (3270457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3270457 .nil))))) (by decide +kernel)
private theorem row9264 : Covered 9264 9265 :=
  one (certified_pair (j:=9264) (d:=99) p1373591743 p1373591941 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p8377367 : Nat.Prime 8377367 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (41, 1), (283, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1373888189 : Nat.Prime 1373888189 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (8377367, 1)]) (.cons p2 (.cons p41 (.cons p8377367 .nil))) (by decide +kernel)
private theorem p451937 : Nat.Prime 451937 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (487, 1)]) (.cons p2 (.cons p29 (.cons p487 .nil))) (by decide +kernel)
private theorem p36154961 : Nat.Prime 36154961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (451937, 1)]) (.cons p2 (.cons p5 (.cons p451937 .nil))) (by decide +kernel)
private theorem p1373888519 : Nat.Prime 1373888519 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (36154961, 1)]) (.cons p2 (.cons p19 (.cons p36154961 .nil))) (by decide +kernel)
private theorem row9265 : Covered 9265 9266 :=
  one (certified_pair (j:=9265) (d:=165) p1373888189 p1373888519 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p128983 : Nat.Prime 128983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p83 .nil))))) (by decide +kernel)
private theorem p1374184883 : Nat.Prime 1374184883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (761, 1), (128983, 1)]) (.cons p2 (.cons p7 (.cons p761 (.cons p128983 .nil)))) (by decide +kernel)
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1374184913 : Nat.Prime 1374184913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7873, 1), (10909, 1)]) (.cons p2 (.cons p7873 (.cons p10909 .nil))) (by decide +kernel)
private theorem row9266 : Covered 9266 9267 :=
  one (certified_pair (j:=9266) (d:=15) p1374184883 p1374184913 (by decide +kernel))
private theorem p52747 : Nat.Prime 52747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1374481327 : Nat.Prime 1374481327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (101, 1), (52747, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p101 (.cons p52747 .nil))))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1374481621 : Nat.Prime 1374481621 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (157, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p157 (.cons p2861 .nil)))))) (by decide +kernel)
private theorem row9267 : Covered 9267 9268 :=
  one (certified_pair (j:=9267) (d:=147) p1374481327 p1374481621 (by decide +kernel))
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p31607 : Nat.Prime 31607 :=
  certified_prime (a:=5) (f:=[(2, 1), (15803, 1)]) (.cons p2 (.cons p15803 .nil)) (by decide +kernel)
private theorem p1374778073 : Nat.Prime 1374778073 :=
  certified_prime (a:=3) (f:=[(2, 3), (5437, 1), (31607, 1)]) (.cons p2 (.cons p5437 (.cons p31607 .nil))) (by decide +kernel)
private theorem p202471 : Nat.Prime 202471 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p397 .nil))))) (by decide +kernel)
private theorem p1374778091 : Nat.Prime 1374778091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (97, 1), (202471, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p202471 .nil))))) (by decide +kernel)
private theorem row9268 : Covered 9268 9269 :=
  one (certified_pair (j:=9268) (d:=9) p1374778073 p1374778091 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p15625849 : Nat.Prime 15625849 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (281, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 (.cons p331 .nil))))) (by decide +kernel)
private theorem p1375074713 : Nat.Prime 1375074713 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (15625849, 1)]) (.cons p2 (.cons p11 (.cons p15625849 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15149 : Nat.Prime 15149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p541 .nil))) (by decide +kernel)
private theorem p1375074731 : Nat.Prime 1375074731 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (313, 1), (15149, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p313 (.cons p15149 .nil))))) (by decide +kernel)
private theorem row9269 : Covered 9269 9270 :=
  one (certified_pair (j:=9269) (d:=9) p1375074713 p1375074731 (by decide +kernel))
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p126019 : Nat.Prime 126019 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7001, 1)]) (.cons p2 (.cons p3 (.cons p7001 .nil))) (by decide +kernel)
private theorem p1375371367 : Nat.Prime 1375371367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (107, 1), (126019, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p107 (.cons p126019 .nil))))) (by decide +kernel)
private theorem p1375371421 : Nat.Prime 1375371421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (59, 1), (83, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p59 (.cons p83 (.cons p151 .nil))))))) (by decide +kernel)
private theorem row9270 : Covered 9270 9271 :=
  one (certified_pair (j:=9270) (d:=27) p1375371367 p1375371421 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11057 : Nat.Prime 11057 :=
  certified_prime (a:=3) (f:=[(2, 4), (691, 1)]) (.cons p2 (.cons p691 .nil)) (by decide +kernel)
private theorem p6368833 : Nat.Prime 6368833 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (11057, 1)]) (.cons p2 (.cons p3 (.cons p11057 .nil))) (by decide +kernel)
private theorem p343916983 : Nat.Prime 343916983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (6368833, 1)]) (.cons p2 (.cons p3 (.cons p6368833 .nil))) (by decide +kernel)
private theorem p1375667933 : Nat.Prime 1375667933 :=
  certified_prime (a:=2) (f:=[(2, 2), (343916983, 1)]) (.cons p2 (.cons p343916983 .nil)) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p38281 : Nat.Prime 38281 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p612497 : Nat.Prime 612497 :=
  certified_prime (a:=3) (f:=[(2, 4), (38281, 1)]) (.cons p2 (.cons p38281 .nil)) (by decide +kernel)
private theorem p1375668263 : Nat.Prime 1375668263 :=
  certified_prime (a:=5) (f:=[(2, 1), (1123, 1), (612497, 1)]) (.cons p2 (.cons p1123 (.cons p612497 .nil))) (by decide +kernel)
private theorem row9271 : Covered 9271 9272 :=
  one (certified_pair (j:=9271) (d:=165) p1375667933 p1375668263 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p31271909 : Nat.Prime 31271909 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (53, 1), (8677, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p8677 .nil)))) (by decide +kernel)
private theorem p1375963997 : Nat.Prime 1375963997 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (31271909, 1)]) (.cons p2 (.cons p11 (.cons p31271909 .nil))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p1335889 : Nat.Prime 1335889 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (9277, 1)]) (.cons p2 (.cons p3 (.cons p9277 .nil))) (by decide +kernel)
private theorem p1375965671 : Nat.Prime 1375965671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (103, 1), (1335889, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p1335889 .nil)))) (by decide +kernel)
private theorem row9272 : Covered 9272 9273 :=
  one (certified_pair (j:=9272) (d:=837) p1375963997 p1375965671 (by decide +kernel))
private theorem p2763577 : Nat.Prime 2763577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1376261347 : Nat.Prime 1376261347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (2763577, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p2763577 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p207769 : Nat.Prime 207769 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (11, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p787 .nil)))) (by decide +kernel)
private theorem p1376261857 : Nat.Prime 1376261857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (23, 1), (207769, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p207769 .nil)))) (by decide +kernel)
private theorem row9273 : Covered 9273 9274 :=
  one (certified_pair (j:=9273) (d:=255) p1376261347 p1376261857 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p11059 : Nat.Prime 11059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1376557967 : Nat.Prime 1376557967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (523, 1), (11059, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p523 (.cons p11059 .nil))))) (by decide +kernel)
private theorem p9421 : Nat.Prime 9421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p36529 : Nat.Prime 36529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p1376558837 : Nat.Prime 1376558837 :=
  certified_prime (a:=2) (f:=[(2, 2), (9421, 1), (36529, 1)]) (.cons p2 (.cons p9421 (.cons p36529 .nil))) (by decide +kernel)
private theorem row9274 : Covered 9274 9275 :=
  one (certified_pair (j:=9274) (d:=435) p1376557967 p1376558837 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2742739 : Nat.Prime 2742739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (307, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p1376854979 : Nat.Prime 1376854979 :=
  certified_prime (a:=2) (f:=[(2, 1), (251, 1), (2742739, 1)]) (.cons p2 (.cons p251 (.cons p2742739 .nil))) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p1376855489 : Nat.Prime 1376855489 :=
  certified_prime (a:=3) (f:=[(2, 6), (3271, 1), (6577, 1)]) (.cons p2 (.cons p3271 (.cons p6577 .nil))) (by decide +kernel)
private theorem row9275 : Covered 9275 9276 :=
  one (certified_pair (j:=9275) (d:=255) p1376854979 p1376855489 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p113011 : Nat.Prime 113011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3767 .nil)))) (by decide +kernel)
private theorem p1377152047 : Nat.Prime 1377152047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (677, 1), (113011, 1)]) (.cons p2 (.cons p3 (.cons p677 (.cons p113011 .nil)))) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p100669 : Nat.Prime 100669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (8389, 1)]) (.cons p2 (.cons p3 (.cons p8389 .nil))) (by decide +kernel)
private theorem p6040141 : Nat.Prime 6040141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (100669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p100669 .nil)))) (by decide +kernel)
private theorem p1377152149 : Nat.Prime 1377152149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (6040141, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6040141 .nil)))) (by decide +kernel)
private theorem row9276 : Covered 9276 9277 :=
  one (certified_pair (j:=9276) (d:=51) p1377152047 p1377152149 (by decide +kernel))
private theorem p782641 : Nat.Prime 782641 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p7826411 : Nat.Prime 7826411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (782641, 1)]) (.cons p2 (.cons p5 (.cons p782641 .nil))) (by decide +kernel)
private theorem p1377448337 : Nat.Prime 1377448337 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (7826411, 1)]) (.cons p2 (.cons p11 (.cons p7826411 .nil))) (by decide +kernel)
private theorem p1377449651 : Nat.Prime 1377449651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (19, 2), (67, 2)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p67 .nil))))) (by decide +kernel)
private theorem row9277 : Covered 9277 9278 :=
  one (certified_pair (j:=9277) (d:=657) p1377448337 p1377449651 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p73121 : Nat.Prime 73121 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p457 .nil))) (by decide +kernel)
private theorem p1377745883 : Nat.Prime 1377745883 :=
  certified_prime (a:=2) (f:=[(2, 1), (9421, 1), (73121, 1)]) (.cons p2 (.cons p9421 (.cons p73121 .nil))) (by decide +kernel)
private theorem p49417 : Nat.Prime 49417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1377745961 : Nat.Prime 1377745961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (41, 1), (49417, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p49417 .nil))))) (by decide +kernel)
private theorem row9278 : Covered 9278 9279 :=
  one (certified_pair (j:=9278) (d:=39) p1377745883 p1377745961 (by decide +kernel))
private theorem p1378042711 : Nat.Prime 1378042711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (127, 1), (131, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p127 (.cons p131 (.cons p251 .nil))))))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p6755113 : Nat.Prime 6755113 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (13, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p1378043053 : Nat.Prime 1378043053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (6755113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p6755113 .nil)))) (by decide +kernel)
private theorem row9279 : Covered 9279 9280 :=
  one (certified_pair (j:=9279) (d:=171) p1378042711 p1378043053 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p288839 : Nat.Prime 288839 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (691, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p691 .nil)))) (by decide +kernel)
private theorem p1378339709 : Nat.Prime 1378339709 :=
  certified_prime (a:=2) (f:=[(2, 2), (1193, 1), (288839, 1)]) (.cons p2 (.cons p1193 (.cons p288839 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1952323 : Nat.Prime 1952323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (3041, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p3041 .nil)))) (by decide +kernel)
private theorem p1378340039 : Nat.Prime 1378340039 :=
  certified_prime (a:=13) (f:=[(2, 1), (353, 1), (1952323, 1)]) (.cons p2 (.cons p353 (.cons p1952323 .nil))) (by decide +kernel)
private theorem row9280 : Covered 9280 9281 :=
  one (certified_pair (j:=9280) (d:=165) p1378339709 p1378340039 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p62665279 : Nat.Prime 62665279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (563, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p563 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p1378636139 : Nat.Prime 1378636139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (62665279, 1)]) (.cons p2 (.cons p11 (.cons p62665279 .nil))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p31907 : Nat.Prime 31907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1378637657 : Nat.Prime 1378637657 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (491, 1), (31907, 1)]) (.cons p2 (.cons p11 (.cons p491 (.cons p31907 .nil)))) (by decide +kernel)
private theorem row9281 : Covered 9281 9282 :=
  one (certified_pair (j:=9281) (d:=759) p1378636139 p1378637657 (by decide +kernel))
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p399691 : Nat.Prime 399691 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4441 .nil)))) (by decide +kernel)
private theorem p1378933951 : Nat.Prime 1378933951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (399691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p399691 .nil))))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p1378933957 : Nat.Prime 1378933957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (2063, 2)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem row9282 : Covered 9282 9283 :=
  one (certified_pair (j:=9282) (d:=3) p1378933951 p1378933957 (by decide +kernel))
private theorem p3573137 : Nat.Prime 3573137 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1), (523, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p523 .nil)))) (by decide +kernel)
private theorem p1379230883 : Nat.Prime 1379230883 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (3573137, 1)]) (.cons p2 (.cons p193 (.cons p3573137 .nil))) (by decide +kernel)
private theorem p29221 : Nat.Prime 29221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p487 .nil)))) (by decide +kernel)
private theorem p1379231201 : Nat.Prime 1379231201 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 2), (59, 1), (29221, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p29221 .nil)))) (by decide +kernel)
private theorem row9283 : Covered 9283 9284 :=
  one (certified_pair (j:=9283) (d:=159) p1379230883 p1379231201 (by decide +kernel))
private theorem p10243 : Nat.Prime 10243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p1379527241 : Nat.Prime 1379527241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (13, 1), (37, 1), (10243, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p37 (.cons p10243 .nil)))))) (by decide +kernel)
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p689764541 : Nat.Prime 689764541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3169, 1), (10883, 1)]) (.cons p2 (.cons p5 (.cons p3169 (.cons p10883 .nil)))) (by decide +kernel)
private theorem p1379529083 : Nat.Prime 1379529083 :=
  certified_prime (a:=2) (f:=[(2, 1), (689764541, 1)]) (.cons p2 (.cons p689764541 .nil)) (by decide +kernel)
private theorem row9284 : Covered 9284 9285 :=
  one (certified_pair (j:=9284) (d:=921) p1379527241 p1379529083 (by decide +kernel))
private theorem p255523 : Nat.Prime 255523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p1533139 : Nat.Prime 1533139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (255523, 1)]) (.cons p2 (.cons p3 (.cons p255523 .nil))) (by decide +kernel)
private theorem p1379825101 : Nat.Prime 1379825101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (1533139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1533139 .nil)))) (by decide +kernel)
private theorem p1543429 : Nat.Prime 1543429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (31, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p461 .nil)))) (by decide +kernel)
private theorem p1379825527 : Nat.Prime 1379825527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (149, 1), (1543429, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p1543429 .nil)))) (by decide +kernel)
private theorem row9285 : Covered 9285 9286 :=
  one (certified_pair (j:=9285) (d:=213) p1379825101 p1379825527 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p1500133 : Nat.Prime 1500133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p839 .nil)))) (by decide +kernel)
private theorem p690061181 : Nat.Prime 690061181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (1500133, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1500133 .nil)))) (by decide +kernel)
private theorem p1380122363 : Nat.Prime 1380122363 :=
  certified_prime (a:=2) (f:=[(2, 1), (690061181, 1)]) (.cons p2 (.cons p690061181 .nil)) (by decide +kernel)
private theorem p23629 : Nat.Prime 23629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1380122633 : Nat.Prime 1380122633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (149, 1), (23629, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p23629 .nil)))) (by decide +kernel)
private theorem row9286 : Covered 9286 9287 :=
  one (certified_pair (j:=9286) (d:=135) p1380122363 p1380122633 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p40600579 : Nat.Prime 40600579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (151, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p151 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p1380419687 : Nat.Prime 1380419687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (40600579, 1)]) (.cons p2 (.cons p17 (.cons p40600579 .nil))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9860141 : Nat.Prime 9860141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (109, 1), (4523, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p4523 .nil)))) (by decide +kernel)
private theorem p1380419741 : Nat.Prime 1380419741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (9860141, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9860141 .nil)))) (by decide +kernel)
private theorem row9287 : Covered 9287 9288 :=
  one (certified_pair (j:=9287) (d:=27) p1380419687 p1380419741 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p1027319 : Nat.Prime 1027319 :=
  certified_prime (a:=13) (f:=[(2, 1), (23, 2), (971, 1)]) (.cons p2 (.cons p23 (.cons p971 .nil))) (by decide +kernel)
private theorem p1380716737 : Nat.Prime 1380716737 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (1027319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1027319 .nil)))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p13687 : Nat.Prime 13687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p2281 .nil))) (by decide +kernel)
private theorem p1380717187 : Nat.Prime 1380717187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (43, 1), (13687, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p43 (.cons p13687 .nil)))))) (by decide +kernel)
private theorem row9288 : Covered 9288 9289 :=
  one (certified_pair (j:=9288) (d:=225) p1380716737 p1380717187 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p690506951 : Nat.Prime 690506951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (37, 1), (71, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p71 (.cons p751 .nil)))))) (by decide +kernel)
private theorem p1381013903 : Nat.Prime 1381013903 :=
  certified_prime (a:=5) (f:=[(2, 1), (690506951, 1)]) (.cons p2 (.cons p690506951 .nil)) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p38749 : Nat.Prime 38749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p3229 .nil))) (by decide +kernel)
private theorem p6277339 : Nat.Prime 6277339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (38749, 1)]) (.cons p2 (.cons p3 (.cons p38749 .nil))) (by decide +kernel)
private theorem p1381014581 : Nat.Prime 1381014581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (6277339, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6277339 .nil)))) (by decide +kernel)
private theorem row9289 : Covered 9289 9290 :=
  one (certified_pair (j:=9289) (d:=339) p1381013903 p1381014581 (by decide +kernel))
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p177091 : Nat.Prime 177091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (5903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5903 .nil)))) (by decide +kernel)
private theorem p1062547 : Nat.Prime 1062547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (177091, 1)]) (.cons p2 (.cons p3 (.cons p177091 .nil))) (by decide +kernel)
private theorem p1381311101 : Nat.Prime 1381311101 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 2), (13, 1), (1062547, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1062547 .nil)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p6454729 : Nat.Prime 6454729 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (7, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p1381312007 : Nat.Prime 1381312007 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (6454729, 1)]) (.cons p2 (.cons p107 (.cons p6454729 .nil))) (by decide +kernel)
private theorem row9290 : Covered 9290 9291 :=
  one (certified_pair (j:=9290) (d:=453) p1381311101 p1381312007 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p1381608373 : Nat.Prime 1381608373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (31, 1), (83, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 (.cons p83 (.cons p1543 .nil)))))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p39443 : Nat.Prime 39443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p76756079 : Nat.Prime 76756079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (139, 1), (39443, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p39443 .nil)))) (by decide +kernel)
private theorem p1381609423 : Nat.Prime 1381609423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (76756079, 1)]) (.cons p2 (.cons p3 (.cons p76756079 .nil))) (by decide +kernel)
private theorem row9291 : Covered 9291 9292 :=
  one (certified_pair (j:=9291) (d:=525) p1381608373 p1381609423 (by decide +kernel))
private theorem p158621 : Nat.Prime 158621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p103 .nil))))) (by decide +kernel)
private theorem p31406959 : Nat.Prime 31406959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (158621, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p158621 .nil)))) (by decide +kernel)
private theorem p690953099 : Nat.Prime 690953099 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (31406959, 1)]) (.cons p2 (.cons p11 (.cons p31406959 .nil))) (by decide +kernel)
private theorem p1381906199 : Nat.Prime 1381906199 :=
  certified_prime (a:=7) (f:=[(2, 1), (690953099, 1)]) (.cons p2 (.cons p690953099 .nil)) (by decide +kernel)
private theorem p20411 : Nat.Prime 20411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p345476587 : Nat.Prime 345476587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (31, 1), (20411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p20411 .nil)))))) (by decide +kernel)
private theorem p1381906349 : Nat.Prime 1381906349 :=
  certified_prime (a:=2) (f:=[(2, 2), (345476587, 1)]) (.cons p2 (.cons p345476587 .nil)) (by decide +kernel)
private theorem row9292 : Covered 9292 9293 :=
  one (certified_pair (j:=9292) (d:=75) p1381906199 p1381906349 (by decide +kernel))
private theorem p187189 : Nat.Prime 187189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p821 .nil)))) (by decide +kernel)
private theorem p1382203577 : Nat.Prime 1382203577 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (71, 1), (187189, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p187189 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6842593 : Nat.Prime 6842593 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (23, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p1382203787 : Nat.Prime 1382203787 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (6842593, 1)]) (.cons p2 (.cons p101 (.cons p6842593 .nil))) (by decide +kernel)
private theorem row9293 : Covered 9293 9294 :=
  one (certified_pair (j:=9293) (d:=105) p1382203577 p1382203787 (by decide +kernel))
private theorem p23531 : Nat.Prime 23531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p181 .nil)))) (by decide +kernel)
private theorem p188249 : Nat.Prime 188249 :=
  certified_prime (a:=3) (f:=[(2, 3), (23531, 1)]) (.cons p2 (.cons p23531 .nil)) (by decide +kernel)
private theorem p230416777 : Nat.Prime 230416777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (188249, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p188249 .nil)))) (by decide +kernel)
private theorem p1382500663 : Nat.Prime 1382500663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (230416777, 1)]) (.cons p2 (.cons p3 (.cons p230416777 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p1382501581 : Nat.Prime 1382501581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (79, 1), (263, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p263 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem row9294 : Covered 9294 9295 :=
  one (certified_pair (j:=9294) (d:=459) p1382500663 p1382501581 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p24799 : Nat.Prime 24799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p4133 .nil))) (by decide +kernel)
private theorem p247991 : Nat.Prime 247991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (24799, 1)]) (.cons p2 (.cons p5 (.cons p24799 .nil))) (by decide +kernel)
private theorem p1382797817 : Nat.Prime 1382797817 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (41, 1), (247991, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p247991 .nil)))) (by decide +kernel)
private theorem p45013 : Nat.Prime 45013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p138279937 : Nat.Prime 138279937 :=
  certified_prime (a:=7) (f:=[(2, 10), (3, 1), (45013, 1)]) (.cons p2 (.cons p3 (.cons p45013 .nil))) (by decide +kernel)
private theorem p1382799371 : Nat.Prime 1382799371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (138279937, 1)]) (.cons p2 (.cons p5 (.cons p138279937 .nil))) (by decide +kernel)
private theorem row9295 : Covered 9295 9296 :=
  one (certified_pair (j:=9295) (d:=777) p1382797817 p1382799371 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p1198523 : Nat.Prime 1198523 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (31, 1), (1487, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p1383095543 : Nat.Prime 1383095543 :=
  certified_prime (a:=5) (f:=[(2, 1), (577, 1), (1198523, 1)]) (.cons p2 (.cons p577 (.cons p1198523 .nil))) (by decide +kernel)
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1383096653 : Nat.Prime 1383096653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (137, 1), (12433, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p137 (.cons p12433 .nil))))) (by decide +kernel)
private theorem row9296 : Covered 9296 9297 :=
  one (certified_pair (j:=9296) (d:=555) p1383095543 p1383096653 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1383393301 : Nat.Prime 1383393301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (41, 1), (47, 1), (2393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p47 (.cons p2393 .nil)))))) (by decide +kernel)
private theorem p10193 : Nat.Prime 10193 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p230565661 : Nat.Prime 230565661 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (29, 1), (10193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p10193 .nil)))))) (by decide +kernel)
private theorem p1383393967 : Nat.Prime 1383393967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (230565661, 1)]) (.cons p2 (.cons p3 (.cons p230565661 .nil))) (by decide +kernel)
private theorem row9297 : Covered 9297 9298 :=
  one (certified_pair (j:=9297) (d:=333) p1383393301 p1383393967 (by decide +kernel))
private theorem p60859 : Nat.Prime 60859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p172961279 : Nat.Prime 172961279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (29, 1), (60859, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p60859 .nil)))) (by decide +kernel)
private theorem p1383690233 : Nat.Prime 1383690233 :=
  certified_prime (a:=3) (f:=[(2, 3), (172961279, 1)]) (.cons p2 (.cons p172961279 .nil)) (by decide +kernel)
private theorem p9923 : Nat.Prime 9923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (41, 1)]) (.cons p2 (.cons p11 (.cons p41 .nil))) (by decide +kernel)
private theorem p59539 : Nat.Prime 59539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9923, 1)]) (.cons p2 (.cons p3 (.cons p9923 .nil))) (by decide +kernel)
private theorem p238157 : Nat.Prime 238157 :=
  certified_prime (a:=2) (f:=[(2, 2), (59539, 1)]) (.cons p2 (.cons p59539 .nil)) (by decide +kernel)
private theorem p1383692171 : Nat.Prime 1383692171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (83, 1), (238157, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p238157 .nil))))) (by decide +kernel)
private theorem row9298 : Covered 9298 9299 :=
  one (certified_pair (j:=9298) (d:=969) p1383690233 p1383692171 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p345997 : Nat.Prime 345997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p3459971 : Nat.Prime 3459971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (345997, 1)]) (.cons p2 (.cons p5 (.cons p345997 .nil))) (by decide +kernel)
private theorem p6919943 : Nat.Prime 6919943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3459971, 1)]) (.cons p2 (.cons p3459971 .nil)) (by decide +kernel)
private theorem p1383988601 : Nat.Prime 1383988601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (6919943, 1)]) (.cons p2 (.cons p5 (.cons p6919943 .nil))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p62908591 : Nat.Prime 62908591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1), (9157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p9157 .nil))))) (by decide +kernel)
private theorem p1383989003 : Nat.Prime 1383989003 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (62908591, 1)]) (.cons p2 (.cons p11 (.cons p62908591 .nil))) (by decide +kernel)
private theorem row9299 : Covered 9299 9300 :=
  one (certified_pair (j:=9299) (d:=201) p1383988601 p1383989003 (by decide +kernel))
private theorem p173209 : Nat.Prime 173209 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (7, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p1384286329 : Nat.Prime 1384286329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (37, 1), (173209, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p173209 .nil)))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p1384286539 : Nat.Prime 1384286539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (631, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p631 (.cons p2879 .nil))))) (by decide +kernel)
private theorem row9300 : Covered 9300 9301 :=
  one (certified_pair (j:=9300) (d:=105) p1384286329 p1384286539 (by decide +kernel))
private theorem p110749 : Nat.Prime 110749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p839 .nil)))) (by decide +kernel)
private theorem p1384583999 : Nat.Prime 1384583999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (47, 1), (110749, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 (.cons p110749 .nil))))) (by decide +kernel)
private theorem p16693 : Nat.Prime 16693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p346146049 : Nat.Prime 346146049 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 4), (16693, 1)]) (.cons p2 (.cons p3 (.cons p16693 .nil))) (by decide +kernel)
private theorem p1384584197 : Nat.Prime 1384584197 :=
  certified_prime (a:=2) (f:=[(2, 2), (346146049, 1)]) (.cons p2 (.cons p346146049 .nil)) (by decide +kernel)
private theorem row9301 : Covered 9301 9302 :=
  one (certified_pair (j:=9301) (d:=99) p1384583999 p1384584197 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p1384881587 : Nat.Prime 1384881587 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (4241, 1), (14843, 1)]) (.cons p2 (.cons p11 (.cons p4241 (.cons p14843 .nil)))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p692441 : Nat.Prime 692441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (2473, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2473 .nil)))) (by decide +kernel)
private theorem p1384882001 : Nat.Prime 1384882001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (692441, 1)]) (.cons p2 (.cons p5 (.cons p692441 .nil))) (by decide +kernel)
private theorem row9302 : Covered 9302 9303 :=
  one (certified_pair (j:=9302) (d:=207) p1384881587 p1384882001 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p25651459 : Nat.Prime 25651459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (79, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p859 .nil))))) (by decide +kernel)
private theorem p1385178787 : Nat.Prime 1385178787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (25651459, 1)]) (.cons p2 (.cons p3 (.cons p25651459 .nil))) (by decide +kernel)
private theorem p1385180257 : Nat.Prime 1385180257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (73, 1), (101, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p101 (.cons p103 .nil)))))) (by decide +kernel)
private theorem row9303 : Covered 9303 9304 :=
  one (certified_pair (j:=9303) (d:=735) p1385178787 p1385180257 (by decide +kernel))
private theorem p59107 : Nat.Prime 59107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p9851 .nil))) (by decide +kernel)
private theorem p236429 : Nat.Prime 236429 :=
  certified_prime (a:=2) (f:=[(2, 2), (59107, 1)]) (.cons p2 (.cons p59107 .nil)) (by decide +kernel)
private theorem p472859 : Nat.Prime 472859 :=
  certified_prime (a:=2) (f:=[(2, 1), (236429, 1)]) (.cons p2 (.cons p236429 .nil)) (by decide +kernel)
private theorem p1385476871 : Nat.Prime 1385476871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (293, 1), (472859, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p472859 .nil)))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1385477693 : Nat.Prime 1385477693 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (563, 1), (4129, 1)]) (.cons p2 (.cons p149 (.cons p563 (.cons p4129 .nil)))) (by decide +kernel)
private theorem row9304 : Covered 9304 9305 :=
  one (certified_pair (j:=9304) (d:=411) p1385476871 p1385477693 (by decide +kernel))
private theorem p23027 : Nat.Prime 23027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p29 (.cons p397 .nil))) (by decide +kernel)
private theorem p138163 : Nat.Prime 138163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23027, 1)]) (.cons p2 (.cons p3 (.cons p23027 .nil))) (by decide +kernel)
private theorem p1385774891 : Nat.Prime 1385774891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (59, 1), (138163, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 (.cons p138163 .nil))))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p55061 : Nat.Prime 55061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2753, 1)]) (.cons p2 (.cons p5 (.cons p2753 .nil))) (by decide +kernel)
private theorem p173221907 : Nat.Prime 173221907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (13, 1), (55061, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p55061 .nil)))) (by decide +kernel)
private theorem p1385775257 : Nat.Prime 1385775257 :=
  certified_prime (a:=3) (f:=[(2, 3), (173221907, 1)]) (.cons p2 (.cons p173221907 .nil)) (by decide +kernel)
private theorem row9305 : Covered 9305 9306 :=
  one (certified_pair (j:=9305) (d:=183) p1385774891 p1385775257 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p6827 : Nat.Prime 6827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3413, 1)]) (.cons p2 (.cons p3413 .nil)) (by decide +kernel)
private theorem p1386072157 : Nat.Prime 1386072157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (2417, 1), (6827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2417 (.cons p6827 .nil))))) (by decide +kernel)
private theorem p24977 : Nat.Prime 24977 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p223 .nil))) (by decide +kernel)
private theorem p1386073639 : Nat.Prime 1386073639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (3083, 1), (24977, 1)]) (.cons p2 (.cons p3 (.cons p3083 (.cons p24977 .nil)))) (by decide +kernel)
private theorem row9306 : Covered 9306 9307 :=
  one (certified_pair (j:=9306) (d:=741) p1386072157 p1386073639 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1386369659 : Nat.Prime 1386369659 :=
  certified_prime (a:=2) (f:=[(2, 1), (367, 1), (557, 1), (3391, 1)]) (.cons p2 (.cons p367 (.cons p557 (.cons p3391 .nil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p173296481 : Nat.Prime 173296481 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (359, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p359 (.cons p431 .nil))))) (by decide +kernel)
private theorem p1386371849 : Nat.Prime 1386371849 :=
  certified_prime (a:=3) (f:=[(2, 3), (173296481, 1)]) (.cons p2 (.cons p173296481 .nil)) (by decide +kernel)
private theorem row9307 : Covered 9307 9308 :=
  one (certified_pair (j:=9307) (d:=1095) p1386369659 p1386371849 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p693334151 : Nat.Prime 693334151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (43, 1), (389, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p389 (.cons p829 .nil))))) (by decide +kernel)
private theorem p1386668303 : Nat.Prime 1386668303 :=
  certified_prime (a:=5) (f:=[(2, 1), (693334151, 1)]) (.cons p2 (.cons p693334151 .nil)) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1873877 : Nat.Prime 1873877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (1621, 1)]) (.cons p2 (.cons p17 (.cons p1621 .nil))) (by decide +kernel)
private theorem p1386668981 : Nat.Prime 1386668981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (1873877, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1873877 .nil)))) (by decide +kernel)
private theorem row9308 : Covered 9308 9309 :=
  one (certified_pair (j:=9308) (d:=339) p1386668303 p1386668981 (by decide +kernel))
private theorem p17491 : Nat.Prime 17491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1386966337 : Nat.Prime 1386966337 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (59, 1), (17491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p17491 .nil))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p1386966787 : Nat.Prime 1386966787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (223, 1), (977, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p977 (.cons p1061 .nil))))) (by decide +kernel)
private theorem row9309 : Covered 9309 9310 :=
  one (certified_pair (j:=9309) (d:=225) p1386966337 p1386966787 (by decide +kernel))
private theorem p164251 : Nat.Prime 164251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1387263947 : Nat.Prime 1387263947 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (103, 1), (164251, 1)]) (.cons p2 (.cons p41 (.cons p103 (.cons p164251 .nil)))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p1387265081 : Nat.Prime 1387265081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4339, 1), (7993, 1)]) (.cons p2 (.cons p5 (.cons p4339 (.cons p7993 .nil)))) (by decide +kernel)
private theorem row9310 : Covered 9310 9311 :=
  one (certified_pair (j:=9310) (d:=567) p1387263947 p1387265081 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p26683873 : Nat.Prime 26683873 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (239, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p1387561397 : Nat.Prime 1387561397 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (26683873, 1)]) (.cons p2 (.cons p13 (.cons p26683873 .nil))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p140527 : Nat.Prime 140527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1387563599 : Nat.Prime 1387563599 :=
  certified_prime (a:=7) (f:=[(2, 1), (4937, 1), (140527, 1)]) (.cons p2 (.cons p4937 (.cons p140527 .nil))) (by decide +kernel)
private theorem row9311 : Covered 9311 9312 :=
  one (certified_pair (j:=9311) (d:=1101) p1387561397 p1387563599 (by decide +kernel))
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p22171 : Nat.Prime 22171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 .nil)))) (by decide +kernel)
private theorem p1387860259 : Nat.Prime 1387860259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10433, 1), (22171, 1)]) (.cons p2 (.cons p3 (.cons p10433 (.cons p22171 .nil)))) (by decide +kernel)
private theorem p688423 : Nat.Prime 688423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p443 .nil))))) (by decide +kernel)
private theorem p1387860769 : Nat.Prime 1387860769 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 2), (7, 1), (688423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p688423 .nil)))) (by decide +kernel)
private theorem row9312 : Covered 9312 9313 :=
  one (certified_pair (j:=9312) (d:=255) p1387860259 p1387860769 (by decide +kernel))
private theorem p10453 : Nat.Prime 10453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p17351981 : Nat.Prime 17351981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (83, 1), (10453, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p10453 .nil)))) (by decide +kernel)
private theorem p1388158481 : Nat.Prime 1388158481 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (17351981, 1)]) (.cons p2 (.cons p5 (.cons p17351981 .nil))) (by decide +kernel)
private theorem p125921 : Nat.Prime 125921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p787 .nil))) (by decide +kernel)
private theorem p251843 : Nat.Prime 251843 :=
  certified_prime (a:=2) (f:=[(2, 1), (125921, 1)]) (.cons p2 (.cons p125921 .nil)) (by decide +kernel)
private theorem p53390717 : Nat.Prime 53390717 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (251843, 1)]) (.cons p2 (.cons p53 (.cons p251843 .nil))) (by decide +kernel)
private theorem p1388158643 : Nat.Prime 1388158643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53390717, 1)]) (.cons p2 (.cons p13 (.cons p53390717 .nil))) (by decide +kernel)
private theorem row9313 : Covered 9313 9314 :=
  one (certified_pair (j:=9313) (d:=81) p1388158481 p1388158643 (by decide +kernel))
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p23929 : Nat.Prime 23929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p1388456297 : Nat.Prime 1388456297 :=
  certified_prime (a:=3) (f:=[(2, 3), (7253, 1), (23929, 1)]) (.cons p2 (.cons p7253 (.cons p23929 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p1388456987 : Nat.Prime 1388456987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (1123, 1), (1879, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p1123 (.cons p1879 .nil))))) (by decide +kernel)
private theorem row9314 : Covered 9314 9315 :=
  one (certified_pair (j:=9314) (d:=345) p1388456297 p1388456987 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1388753917 : Nat.Prime 1388753917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1741, 1), (6043, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1741 (.cons p6043 .nil))))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p1388755591 : Nat.Prime 1388755591 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (5737, 1), (8069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5737 (.cons p8069 .nil))))) (by decide +kernel)
private theorem row9315 : Covered 9315 9316 :=
  one (certified_pair (j:=9315) (d:=837) p1388753917 p1388755591 (by decide +kernel))
private theorem p40153 : Nat.Prime 40153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p1389052883 : Nat.Prime 1389052883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (353, 1), (40153, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p40153 .nil)))) (by decide +kernel)
private theorem p1389052913 : Nat.Prime 1389052913 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 2), (19, 2), (1423, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p1423 .nil)))) (by decide +kernel)
private theorem row9316 : Covered 9316 9317 :=
  one (certified_pair (j:=9316) (d:=15) p1389052883 p1389052913 (by decide +kernel))
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p760871 : Nat.Prime 760871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (6917, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6917 .nil)))) (by decide +kernel)
private theorem p1389350447 : Nat.Prime 1389350447 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (83, 1), (760871, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p760871 .nil)))) (by decide +kernel)
private theorem p1263047 : Nat.Prime 1263047 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (73, 1), (211, 1)]) (.cons p2 (.cons p41 (.cons p73 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1389351701 : Nat.Prime 1389351701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (1263047, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1263047 .nil)))) (by decide +kernel)
private theorem row9317 : Covered 9317 9318 :=
  one (certified_pair (j:=9317) (d:=627) p1389350447 p1389351701 (by decide +kernel))
private theorem p77202737 : Nat.Prime 77202737 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (239, 1), (1553, 1)]) (.cons p2 (.cons p13 (.cons p239 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p1389649267 : Nat.Prime 1389649267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (77202737, 1)]) (.cons p2 (.cons p3 (.cons p77202737 .nil))) (by decide +kernel)
private theorem p67801 : Nat.Prime 67801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1389649297 : Nat.Prime 1389649297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (61, 1), (67801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p67801 .nil))))) (by decide +kernel)
private theorem row9318 : Covered 9318 9319 :=
  one (certified_pair (j:=9318) (d:=15) p1389649267 p1389649297 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p1389947483 : Nat.Prime 1389947483 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (2687, 1), (3359, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2687 (.cons p3359 .nil))))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p1389947561 : Nat.Prime 1389947561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (229, 1), (3701, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p229 (.cons p3701 .nil))))) (by decide +kernel)
private theorem row9319 : Covered 9319 9320 :=
  one (certified_pair (j:=9319) (d:=39) p1389947483 p1389947561 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p21722587 : Nat.Prime 21722587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (89, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 (.cons p2141 .nil))))) (by decide +kernel)
private theorem p1390245569 : Nat.Prime 1390245569 :=
  certified_prime (a:=3) (f:=[(2, 6), (21722587, 1)]) (.cons p2 (.cons p21722587 .nil)) (by decide +kernel)
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p340079 : Nat.Prime 340079 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (7393, 1)]) (.cons p2 (.cons p23 (.cons p7393 .nil))) (by decide +kernel)
private theorem p680159 : Nat.Prime 680159 :=
  certified_prime (a:=7) (f:=[(2, 1), (340079, 1)]) (.cons p2 (.cons p340079 .nil)) (by decide +kernel)
private theorem p1360319 : Nat.Prime 1360319 :=
  certified_prime (a:=7) (f:=[(2, 1), (680159, 1)]) (.cons p2 (.cons p680159 .nil)) (by decide +kernel)
private theorem p1390246019 : Nat.Prime 1390246019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (1360319, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p1360319 .nil)))) (by decide +kernel)
private theorem row9320 : Covered 9320 9321 :=
  one (certified_pair (j:=9320) (d:=225) p1390245569 p1390246019 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p8277047 : Nat.Prime 8277047 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (67, 1), (3251, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p3251 .nil)))) (by decide +kernel)
private theorem p1390543897 : Nat.Prime 1390543897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (8277047, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8277047 .nil)))) (by decide +kernel)
private theorem p28433 : Nat.Prime 28433 :=
  certified_prime (a:=3) (f:=[(2, 4), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p1390544299 : Nat.Prime 1390544299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (19, 1), (28433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 (.cons p28433 .nil)))))) (by decide +kernel)
private theorem row9321 : Covered 9321 9322 :=
  one (certified_pair (j:=9321) (d:=201) p1390543897 p1390544299 (by decide +kernel))
private theorem p16741 : Nat.Prime 16741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1390842281 : Nat.Prime 1390842281 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (31, 1), (67, 1), (16741, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p67 (.cons p16741 .nil))))) (by decide +kernel)
private theorem p666751 : Nat.Prime 666751 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1390842587 : Nat.Prime 1390842587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (149, 1), (666751, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p666751 .nil)))) (by decide +kernel)
private theorem row9322 : Covered 9322 9323 :=
  one (certified_pair (j:=9322) (d:=153) p1390842281 p1390842587 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p54443 : Nat.Prime 54443 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (167, 1)]) (.cons p2 (.cons p163 (.cons p167 .nil))) (by decide +kernel)
private theorem p108887 : Nat.Prime 108887 :=
  certified_prime (a:=5) (f:=[(2, 1), (54443, 1)]) (.cons p2 (.cons p54443 .nil)) (by decide +kernel)
private theorem p1391140313 : Nat.Prime 1391140313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1597, 1), (108887, 1)]) (.cons p2 (.cons p1597 (.cons p108887 .nil))) (by decide +kernel)
private theorem p24749 : Nat.Prime 24749 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (269, 1)]) (.cons p2 (.cons p23 (.cons p269 .nil))) (by decide +kernel)
private theorem p1391141291 : Nat.Prime 1391141291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (73, 1), (24749, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p73 (.cons p24749 .nil)))))) (by decide +kernel)
private theorem row9323 : Covered 9323 9324 :=
  one (certified_pair (j:=9323) (d:=489) p1391140313 p1391141291 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p655103 : Nat.Prime 655103 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73, 1), (641, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p641 .nil)))) (by decide +kernel)
private theorem p1391438773 : Nat.Prime 1391438773 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (59, 1), (655103, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p655103 .nil)))) (by decide +kernel)
private theorem p1391439631 : Nat.Prime 1391439631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 2), (101, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p101 (.cons p227 .nil))))))) (by decide +kernel)
private theorem row9324 : Covered 9324 9325 :=
  one (certified_pair (j:=9324) (d:=429) p1391438773 p1391439631 (by decide +kernel))
private theorem p139173751 : Nat.Prime 139173751 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 4), (89, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p139 .nil))))) (by decide +kernel)
private theorem p1391737511 : Nat.Prime 1391737511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (139173751, 1)]) (.cons p2 (.cons p5 (.cons p139173751 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p347934439 : Nat.Prime 347934439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2099, 1), (9209, 1)]) (.cons p2 (.cons p3 (.cons p2099 (.cons p9209 .nil)))) (by decide +kernel)
private theorem p1391737757 : Nat.Prime 1391737757 :=
  certified_prime (a:=2) (f:=[(2, 2), (347934439, 1)]) (.cons p2 (.cons p347934439 .nil)) (by decide +kernel)
private theorem row9325 : Covered 9325 9326 :=
  one (certified_pair (j:=9325) (d:=123) p1391737511 p1391737757 (by decide +kernel))
private theorem p1392034697 : Nat.Prime 1392034697 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (659, 1), (1069, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p659 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p30089 : Nat.Prime 30089 :=
  certified_prime (a:=3) (f:=[(2, 3), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p696018749 : Nat.Prime 696018749 :=
  certified_prime (a:=2) (f:=[(2, 2), (5783, 1), (30089, 1)]) (.cons p2 (.cons p5783 (.cons p30089 .nil))) (by decide +kernel)
private theorem p1392037499 : Nat.Prime 1392037499 :=
  certified_prime (a:=2) (f:=[(2, 1), (696018749, 1)]) (.cons p2 (.cons p696018749 .nil)) (by decide +kernel)
private theorem row9326 : Covered 9326 9327 :=
  one (certified_pair (j:=9326) (d:=1401) p1392034697 p1392037499 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p1392334549 : Nat.Prime 1392334549 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (11, 1), (73, 1), (131, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p131 (.cons p1103 .nil)))))) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p56779 : Nat.Prime 56779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9463, 1)]) (.cons p2 (.cons p3 (.cons p9463 .nil))) (by decide +kernel)
private theorem p1392334639 : Nat.Prime 1392334639 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (61, 1), (67, 1), (56779, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p67 (.cons p56779 .nil))))) (by decide +kernel)
private theorem row9327 : Covered 9327 9328 :=
  one (certified_pair (j:=9327) (d:=45) p1392334549 p1392334639 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p710527 : Nat.Prime 710527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p1392632921 : Nat.Prime 1392632921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (710527, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p710527 .nil)))) (by decide +kernel)
private theorem p19333 : Nat.Prime 19333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p36017 : Nat.Prime 36017 :=
  certified_prime (a:=3) (f:=[(2, 4), (2251, 1)]) (.cons p2 (.cons p2251 .nil)) (by decide +kernel)
private theorem p1392633323 : Nat.Prime 1392633323 :=
  certified_prime (a:=2) (f:=[(2, 1), (19333, 1), (36017, 1)]) (.cons p2 (.cons p19333 (.cons p36017 .nil))) (by decide +kernel)
private theorem row9328 : Covered 9328 9329 :=
  one (certified_pair (j:=9328) (d:=201) p1392632921 p1392633323 (by decide +kernel))
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p56891 : Nat.Prime 56891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5689, 1)]) (.cons p2 (.cons p5 (.cons p5689 .nil))) (by decide +kernel)
private theorem p113783 : Nat.Prime 113783 :=
  certified_prime (a:=5) (f:=[(2, 1), (56891, 1)]) (.cons p2 (.cons p56891 .nil)) (by decide +kernel)
private theorem p1392931487 : Nat.Prime 1392931487 :=
  certified_prime (a:=5) (f:=[(2, 1), (6121, 1), (113783, 1)]) (.cons p2 (.cons p6121 (.cons p113783 .nil))) (by decide +kernel)
private theorem p39079 : Nat.Prime 39079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1392931877 : Nat.Prime 1392931877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (67, 1), (39079, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p67 (.cons p39079 .nil))))) (by decide +kernel)
private theorem row9329 : Covered 9329 9330 :=
  one (certified_pair (j:=9329) (d:=195) p1392931487 p1392931877 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p1393228087 : Nat.Prime 1393228087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (1931, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1931 (.cons p6329 .nil))))) (by decide +kernel)
private theorem p42373 : Nat.Prime 42373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p169493 : Nat.Prime 169493 :=
  certified_prime (a:=2) (f:=[(2, 2), (42373, 1)]) (.cons p2 (.cons p42373 .nil)) (by decide +kernel)
private theorem p1393232461 : Nat.Prime 1393232461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (137, 1), (169493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p169493 .nil))))) (by decide +kernel)
private theorem row9330 : Covered 9330 9331 :=
  one (certified_pair (j:=9330) (d:=2187) p1393228087 p1393232461 (by decide +kernel))
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p696764429 : Nat.Prime 696764429 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (577, 1), (15889, 1)]) (.cons p2 (.cons p19 (.cons p577 (.cons p15889 .nil)))) (by decide +kernel)
private theorem p1393528859 : Nat.Prime 1393528859 :=
  certified_prime (a:=2) (f:=[(2, 1), (696764429, 1)]) (.cons p2 (.cons p696764429 .nil)) (by decide +kernel)
private theorem p174191117 : Nat.Prime 174191117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (37, 1), (71, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p71 (.cons p137 .nil))))) (by decide +kernel)
private theorem p1393528937 : Nat.Prime 1393528937 :=
  certified_prime (a:=3) (f:=[(2, 3), (174191117, 1)]) (.cons p2 (.cons p174191117 .nil)) (by decide +kernel)
private theorem row9331 : Covered 9331 9332 :=
  one (certified_pair (j:=9331) (d:=39) p1393528859 p1393528937 (by decide +kernel))
private theorem p1393827221 : Nat.Prime 1393827221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (773, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p773 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p1473391 : Nat.Prime 1473391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p1393827887 : Nat.Prime 1393827887 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (43, 1), (1473391, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p1473391 .nil)))) (by decide +kernel)
private theorem row9332 : Covered 9332 9333 :=
  one (certified_pair (j:=9332) (d:=333) p1393827221 p1393827887 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p1394126161 : Nat.Prime 1394126161 :=
  certified_prime (a:=33) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (499, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p499 (.cons p1663 .nil)))))) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p9887 : Nat.Prime 9887 :=
  certified_prime (a:=5) (f:=[(2, 1), (4943, 1)]) (.cons p2 (.cons p4943 .nil)) (by decide +kernel)
private theorem p1394126323 : Nat.Prime 1394126323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (331, 1), (9887, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p331 (.cons p9887 .nil))))) (by decide +kernel)
private theorem row9333 : Covered 9333 9334 :=
  one (certified_pair (j:=9333) (d:=81) p1394126161 p1394126323 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2185619 : Nat.Prime 2185619 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1), (3889, 1)]) (.cons p2 (.cons p281 (.cons p3889 .nil))) (by decide +kernel)
private theorem p1394424923 : Nat.Prime 1394424923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (2185619, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p2185619 .nil)))) (by decide +kernel)
private theorem p1394425001 : Nat.Prime 1394425001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 5), (17, 2), (193, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p193 .nil)))) (by decide +kernel)
private theorem row9334 : Covered 9334 9335 :=
  one (certified_pair (j:=9334) (d:=39) p1394424923 p1394425001 (by decide +kernel))
private theorem p4030993 : Nat.Prime 4030993 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (7, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1394723579 : Nat.Prime 1394723579 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (4030993, 1)]) (.cons p2 (.cons p173 (.cons p4030993 .nil))) (by decide +kernel)
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p1394723849 : Nat.Prime 1394723849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (523, 1), (6803, 1)]) (.cons p2 (.cons p7 (.cons p523 (.cons p6803 .nil)))) (by decide +kernel)
private theorem row9335 : Covered 9335 9336 :=
  one (certified_pair (j:=9335) (d:=135) p1394723579 p1394723849 (by decide +kernel))
private theorem p487429 : Nat.Prime 487429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (151, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p269 .nil)))) (by decide +kernel)
private theorem p1395021799 : Nat.Prime 1395021799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (53, 1), (487429, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p487429 .nil)))) (by decide +kernel)
private theorem p23827 : Nat.Prime 23827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1395023197 : Nat.Prime 1395023197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (41, 1), (23827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 (.cons p23827 .nil)))))) (by decide +kernel)
private theorem row9336 : Covered 9336 9337 :=
  one (certified_pair (j:=9336) (d:=699) p1395021799 p1395023197 (by decide +kernel))
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p139532089 : Nat.Prime 139532089 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1163, 1), (4999, 1)]) (.cons p2 (.cons p3 (.cons p1163 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p1395320891 : Nat.Prime 1395320891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (139532089, 1)]) (.cons p2 (.cons p5 (.cons p139532089 .nil))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p66877 : Nat.Prime 66877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p5573 .nil))) (by decide +kernel)
private theorem p174415217 : Nat.Prime 174415217 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1), (66877, 1)]) (.cons p2 (.cons p163 (.cons p66877 .nil))) (by decide +kernel)
private theorem p1395321737 : Nat.Prime 1395321737 :=
  certified_prime (a:=3) (f:=[(2, 3), (174415217, 1)]) (.cons p2 (.cons p174415217 .nil)) (by decide +kernel)
private theorem row9337 : Covered 9337 9338 :=
  one (certified_pair (j:=9337) (d:=423) p1395320891 p1395321737 (by decide +kernel))
private theorem p44617 : Nat.Prime 44617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6067913 : Nat.Prime 6067913 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (44617, 1)]) (.cons p2 (.cons p17 (.cons p44617 .nil))) (by decide +kernel)
private theorem p1395619991 : Nat.Prime 1395619991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (6067913, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p6067913 .nil)))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p534311 : Nat.Prime 534311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p449 .nil))))) (by decide +kernel)
private theorem p1395620333 : Nat.Prime 1395620333 :=
  certified_prime (a:=2) (f:=[(2, 2), (653, 1), (534311, 1)]) (.cons p2 (.cons p653 (.cons p534311 .nil))) (by decide +kernel)
private theorem row9338 : Covered 9338 9339 :=
  one (certified_pair (j:=9338) (d:=171) p1395619991 p1395620333 (by decide +kernel))
private theorem p1395918613 : Nat.Prime 1395918613 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (47, 1), (179, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p179 (.cons p419 .nil)))))) (by decide +kernel)
private theorem p248827 : Nat.Prime 248827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p367 .nil)))) (by decide +kernel)
private theorem p1395919471 : Nat.Prime 1395919471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (248827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p248827 .nil)))))) (by decide +kernel)
private theorem row9339 : Covered 9339 9340 :=
  one (certified_pair (j:=9339) (d:=429) p1395918613 p1395919471 (by decide +kernel))
private theorem p10907951 : Nat.Prime 10907951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (269, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p811 .nil)))) (by decide +kernel)
private theorem p1396217729 : Nat.Prime 1396217729 :=
  certified_prime (a:=3) (f:=[(2, 7), (10907951, 1)]) (.cons p2 (.cons p10907951 .nil)) (by decide +kernel)
private theorem p4623239 : Nat.Prime 4623239 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (79, 1), (1009, 1)]) (.cons p2 (.cons p29 (.cons p79 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p1396218179 : Nat.Prime 1396218179 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (4623239, 1)]) (.cons p2 (.cons p151 (.cons p4623239 .nil))) (by decide +kernel)
private theorem row9340 : Covered 9340 9341 :=
  one (certified_pair (j:=9340) (d:=225) p1396217729 p1396218179 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p133103 : Nat.Prime 133103 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (1091, 1)]) (.cons p2 (.cons p61 (.cons p1091 .nil))) (by decide +kernel)
private theorem p16238567 : Nat.Prime 16238567 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (133103, 1)]) (.cons p2 (.cons p61 (.cons p133103 .nil))) (by decide +kernel)
private theorem p1396516763 : Nat.Prime 1396516763 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (16238567, 1)]) (.cons p2 (.cons p43 (.cons p16238567 .nil))) (by decide +kernel)
private theorem p8867 : Nat.Prime 8867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p19687 : Nat.Prime 19687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p193 .nil)))) (by decide +kernel)
private theorem p1396517033 : Nat.Prime 1396517033 :=
  certified_prime (a:=3) (f:=[(2, 3), (8867, 1), (19687, 1)]) (.cons p2 (.cons p8867 (.cons p19687 .nil))) (by decide +kernel)
private theorem row9341 : Covered 9341 9342 :=
  one (certified_pair (j:=9341) (d:=135) p1396516763 p1396517033 (by decide +kernel))
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p2024369 : Nat.Prime 2024369 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (5501, 1)]) (.cons p2 (.cons p23 (.cons p5501 .nil))) (by decide +kernel)
private theorem p1396814611 : Nat.Prime 1396814611 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (2024369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p2024369 .nil))))) (by decide +kernel)
private theorem p7537 : Nat.Prime 7537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p1396817137 : Nat.Prime 1396817137 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4), (11, 1), (13, 1), (7537, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p7537 .nil))))) (by decide +kernel)
private theorem row9342 : Covered 9342 9343 :=
  one (certified_pair (j:=9342) (d:=1263) p1396814611 p1396817137 (by decide +kernel))
private theorem p349278703 : Nat.Prime 349278703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (59, 1), (127, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p127 (.cons p457 .nil)))))) (by decide +kernel)
private theorem p1397114813 : Nat.Prime 1397114813 :=
  certified_prime (a:=2) (f:=[(2, 2), (349278703, 1)]) (.cons p2 (.cons p349278703 .nil)) (by decide +kernel)
private theorem p1397114951 : Nat.Prime 1397114951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (11, 1), (47, 1), (1103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p47 (.cons p1103 .nil)))))) (by decide +kernel)
private theorem row9343 : Covered 9343 9344 :=
  one (certified_pair (j:=9343) (d:=69) p1397114813 p1397114951 (by decide +kernel))
private theorem p28751 : Nat.Prime 28751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 4), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p698706803 : Nat.Prime 698706803 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (419, 1), (28751, 1)]) (.cons p2 (.cons p29 (.cons p419 (.cons p28751 .nil)))) (by decide +kernel)
private theorem p1397413607 : Nat.Prime 1397413607 :=
  certified_prime (a:=5) (f:=[(2, 1), (698706803, 1)]) (.cons p2 (.cons p698706803 .nil)) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p19408531 : Nat.Prime 19408531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (523, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p523 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p349353559 : Nat.Prime 349353559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19408531, 1)]) (.cons p2 (.cons p3 (.cons p19408531 .nil))) (by decide +kernel)
private theorem p1397414237 : Nat.Prime 1397414237 :=
  certified_prime (a:=2) (f:=[(2, 2), (349353559, 1)]) (.cons p2 (.cons p349353559 .nil)) (by decide +kernel)
private theorem row9344 : Covered 9344 9345 :=
  one (certified_pair (j:=9344) (d:=315) p1397413607 p1397414237 (by decide +kernel))
private theorem p301751 : Nat.Prime 301751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (17, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p603503 : Nat.Prime 603503 :=
  certified_prime (a:=5) (f:=[(2, 1), (301751, 1)]) (.cons p2 (.cons p301751 .nil)) (by decide +kernel)
private theorem p1397712949 : Nat.Prime 1397712949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (193, 1), (603503, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p603503 .nil)))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p41399 : Nat.Prime 41399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2957, 1)]) (.cons p2 (.cons p7 (.cons p2957 .nil))) (by decide +kernel)
private theorem p1397713039 : Nat.Prime 1397713039 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (17, 1), (331, 1), (41399, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p331 (.cons p41399 .nil))))) (by decide +kernel)
private theorem row9345 : Covered 9345 9346 :=
  one (certified_pair (j:=9345) (d:=45) p1397712949 p1397713039 (by decide +kernel))
private theorem p1825081 : Nat.Prime 1825081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (67, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p227 .nil))))) (by decide +kernel)
private theorem p1398012047 : Nat.Prime 1398012047 :=
  certified_prime (a:=5) (f:=[(2, 1), (383, 1), (1825081, 1)]) (.cons p2 (.cons p383 (.cons p1825081 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p79777 : Nat.Prime 79777 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p1398012149 : Nat.Prime 1398012149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (337, 1), (79777, 1)]) (.cons p2 (.cons p13 (.cons p337 (.cons p79777 .nil)))) (by decide +kernel)
private theorem row9346 : Covered 9346 9347 :=
  one (certified_pair (j:=9346) (d:=51) p1398012047 p1398012149 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p16573 : Nat.Prime 16573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p99439 : Nat.Prime 99439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16573, 1)]) (.cons p2 (.cons p3 (.cons p16573 .nil))) (by decide +kernel)
private theorem p1398311219 : Nat.Prime 1398311219 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (89, 1), (99439, 1)]) (.cons p2 (.cons p79 (.cons p89 (.cons p99439 .nil)))) (by decide +kernel)
private theorem p7547 : Nat.Prime 7547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p452821 : Nat.Prime 452821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7547 .nil)))) (by decide +kernel)
private theorem p1398311249 : Nat.Prime 1398311249 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1), (452821, 1)]) (.cons p2 (.cons p193 (.cons p452821 .nil))) (by decide +kernel)
private theorem row9347 : Covered 9347 9348 :=
  one (certified_pair (j:=9347) (d:=15) p1398311219 p1398311249 (by decide +kernel))
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p526189 : Nat.Prime 526189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (3373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3373 .nil)))) (by decide +kernel)
private theorem p1398610363 : Nat.Prime 1398610363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1), (526189, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p526189 .nil)))) (by decide +kernel)
private theorem p63689 : Nat.Prime 63689 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (419, 1)]) (.cons p2 (.cons p19 (.cons p419 .nil))) (by decide +kernel)
private theorem p1398610441 : Nat.Prime 1398610441 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (61, 1), (63689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p63689 .nil))))) (by decide +kernel)
private theorem row9348 : Covered 9348 9349 :=
  one (certified_pair (j:=9348) (d:=39) p1398610363 p1398610441 (by decide +kernel))
private theorem p1398909101 : Nat.Prime 1398909101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (31, 1), (311, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p311 (.cons p1451 .nil))))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p999221 : Nat.Prime 999221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p1998443 : Nat.Prime 1998443 :=
  certified_prime (a:=2) (f:=[(2, 1), (999221, 1)]) (.cons p2 (.cons p999221 .nil)) (by decide +kernel)
private theorem p699455051 : Nat.Prime 699455051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (1998443, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1998443 .nil)))) (by decide +kernel)
private theorem p1398910103 : Nat.Prime 1398910103 :=
  certified_prime (a:=5) (f:=[(2, 1), (699455051, 1)]) (.cons p2 (.cons p699455051 .nil)) (by decide +kernel)
private theorem row9349 : Covered 9349 9350 :=
  one (certified_pair (j:=9349) (d:=501) p1398909101 p1398910103 (by decide +kernel))
private theorem p16879 : Nat.Prime 16879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p202549 : Nat.Prime 202549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (16879, 1)]) (.cons p2 (.cons p3 (.cons p16879 .nil))) (by decide +kernel)
private theorem p4456079 : Nat.Prime 4456079 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (202549, 1)]) (.cons p2 (.cons p11 (.cons p202549 .nil))) (by decide +kernel)
private theorem p1399208807 : Nat.Prime 1399208807 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (4456079, 1)]) (.cons p2 (.cons p157 (.cons p4456079 .nil))) (by decide +kernel)
private theorem p27457 : Nat.Prime 27457 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9994349 : Nat.Prime 9994349 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (27457, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p27457 .nil)))) (by decide +kernel)
private theorem p1399208861 : Nat.Prime 1399208861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (9994349, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9994349 .nil)))) (by decide +kernel)
private theorem row9350 : Covered 9350 9351 :=
  one (certified_pair (j:=9350) (d:=27) p1399208807 p1399208861 (by decide +kernel))
private theorem p378041 : Nat.Prime 378041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (727, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p727 .nil)))) (by decide +kernel)
private theorem p1399507783 : Nat.Prime 1399507783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (617, 1), (378041, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p378041 .nil)))) (by decide +kernel)
private theorem p1399508413 : Nat.Prime 1399508413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (173, 1), (389, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p389 (.cons p1733 .nil))))) (by decide +kernel)
private theorem row9351 : Covered 9351 9352 :=
  one (certified_pair (j:=9351) (d:=315) p1399507783 p1399508413 (by decide +kernel))
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p36319 : Nat.Prime 36319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6053, 1)]) (.cons p2 (.cons p3 (.cons p6053 .nil))) (by decide +kernel)
private theorem p1399806899 : Nat.Prime 1399806899 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2753, 1), (36319, 1)]) (.cons p2 (.cons p7 (.cons p2753 (.cons p36319 .nil)))) (by decide +kernel)
private theorem p118387 : Nat.Prime 118387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (6577, 1)]) (.cons p2 (.cons p3 (.cons p6577 .nil))) (by decide +kernel)
private theorem p1399807889 : Nat.Prime 1399807889 :=
  certified_prime (a:=3) (f:=[(2, 4), (739, 1), (118387, 1)]) (.cons p2 (.cons p739 (.cons p118387 .nil))) (by decide +kernel)
private theorem row9352 : Covered 9352 9353 :=
  one (certified_pair (j:=9352) (d:=495) p1399806899 p1399807889 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p1400106251 : Nat.Prime 1400106251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 5), (83, 1), (2699, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p2699 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p441953 : Nat.Prime 441953 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1973, 1)]) (.cons p2 (.cons p7 (.cons p1973 .nil))) (by decide +kernel)
private theorem p15910309 : Nat.Prime 15910309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (441953, 1)]) (.cons p2 (.cons p3 (.cons p441953 .nil))) (by decide +kernel)
private theorem p1400107193 : Nat.Prime 1400107193 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (15910309, 1)]) (.cons p2 (.cons p11 (.cons p15910309 .nil))) (by decide +kernel)
private theorem row9353 : Covered 9353 9354 :=
  one (certified_pair (j:=9353) (d:=471) p1400106251 p1400107193 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p1261627 : Nat.Prime 1261627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (5683, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p5683 .nil)))) (by decide +kernel)
private theorem p1400405971 : Nat.Prime 1400405971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (1261627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p1261627 .nil))))) (by decide +kernel)
private theorem p87613 : Nat.Prime 87613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1400406193 : Nat.Prime 1400406193 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (37, 1), (87613, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p87613 .nil)))) (by decide +kernel)
private theorem row9354 : Covered 9354 9355 :=
  one (certified_pair (j:=9354) (d:=111) p1400405971 p1400406193 (by decide +kernel))
private theorem p140070523 : Nat.Prime 140070523 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (43, 1), (97, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p97 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p1400705231 : Nat.Prime 1400705231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (140070523, 1)]) (.cons p2 (.cons p5 (.cons p140070523 .nil))) (by decide +kernel)
private theorem p621983 : Nat.Prime 621983 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (1013, 1)]) (.cons p2 (.cons p307 (.cons p1013 .nil))) (by decide +kernel)
private theorem p1400705717 : Nat.Prime 1400705717 :=
  certified_prime (a:=2) (f:=[(2, 2), (563, 1), (621983, 1)]) (.cons p2 (.cons p563 (.cons p621983 .nil))) (by decide +kernel)
private theorem row9355 : Covered 9355 9356 :=
  one (certified_pair (j:=9355) (d:=243) p1400705231 p1400705717 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p20047 : Nat.Prime 20047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p1401004643 : Nat.Prime 1401004643 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (421, 1), (20047, 1)]) (.cons p2 (.cons p83 (.cons p421 (.cons p20047 .nil)))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p101581 : Nat.Prime 101581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p1401005153 : Nat.Prime 1401005153 :=
  certified_prime (a:=3) (f:=[(2, 5), (431, 1), (101581, 1)]) (.cons p2 (.cons p431 (.cons p101581 .nil))) (by decide +kernel)
private theorem row9356 : Covered 9356 9357 :=
  one (certified_pair (j:=9356) (d:=255) p1401004643 p1401005153 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p233550571 : Nat.Prime 233550571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 3), (5849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5849 .nil))))) (by decide +kernel)
private theorem p1401303427 : Nat.Prime 1401303427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (233550571, 1)]) (.cons p2 (.cons p3 (.cons p233550571 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1401305281 : Nat.Prime 1401305281 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 1), (523, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p523 (.cons p2791 .nil))))) (by decide +kernel)
private theorem row9357 : Covered 9357 9358 :=
  one (certified_pair (j:=9357) (d:=927) p1401303427 p1401305281 (by decide +kernel))
private theorem p612589 : Nat.Prime 612589 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (71, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p719 .nil)))) (by decide +kernel)
private theorem p31854629 : Nat.Prime 31854629 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (612589, 1)]) (.cons p2 (.cons p13 (.cons p612589 .nil))) (by decide +kernel)
private theorem p1401603677 : Nat.Prime 1401603677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31854629, 1)]) (.cons p2 (.cons p11 (.cons p31854629 .nil))) (by decide +kernel)
private theorem p1481611 : Nat.Prime 1481611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p1401604007 : Nat.Prime 1401604007 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (43, 1), (1481611, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p1481611 .nil)))) (by decide +kernel)
private theorem row9358 : Covered 9358 9359 :=
  one (certified_pair (j:=9358) (d:=165) p1401603677 p1401604007 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p115061 : Nat.Prime 115061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p523 .nil)))) (by decide +kernel)
private theorem p700951613 : Nat.Prime 700951613 :=
  certified_prime (a:=2) (f:=[(2, 2), (1523, 1), (115061, 1)]) (.cons p2 (.cons p1523 (.cons p115061 .nil))) (by decide +kernel)
private theorem p1401903227 : Nat.Prime 1401903227 :=
  certified_prime (a:=2) (f:=[(2, 1), (700951613, 1)]) (.cons p2 (.cons p700951613 .nil)) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p1401903497 : Nat.Prime 1401903497 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3037, 1), (8243, 1)]) (.cons p2 (.cons p7 (.cons p3037 (.cons p8243 .nil)))) (by decide +kernel)
private theorem row9359 : Covered 9359 9360 :=
  one (certified_pair (j:=9359) (d:=135) p1401903227 p1401903497 (by decide +kernel))
private theorem p529933 : Nat.Prime 529933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p79 .nil))))) (by decide +kernel)
private theorem p1402202719 : Nat.Prime 1402202719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (529933, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p529933 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p116850259 : Nat.Prime 116850259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (61, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p61 (.cons p661 .nil)))))) (by decide +kernel)
private theorem p1402203109 : Nat.Prime 1402203109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (116850259, 1)]) (.cons p2 (.cons p3 (.cons p116850259 .nil))) (by decide +kernel)
private theorem row9360 : Covered 9360 9361 :=
  one (certified_pair (j:=9360) (d:=195) p1402202719 p1402203109 (by decide +kernel))
private theorem p22621 : Nat.Prime 22621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p175312751 : Nat.Prime 175312751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (31, 1), (22621, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p22621 .nil)))) (by decide +kernel)
private theorem p1402502009 : Nat.Prime 1402502009 :=
  certified_prime (a:=3) (f:=[(2, 3), (175312751, 1)]) (.cons p2 (.cons p175312751 .nil)) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p231589 : Nat.Prime 231589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p919 .nil)))) (by decide +kernel)
private theorem p701251493 : Nat.Prime 701251493 :=
  certified_prime (a:=2) (f:=[(2, 2), (757, 1), (231589, 1)]) (.cons p2 (.cons p757 (.cons p231589 .nil))) (by decide +kernel)
private theorem p1402502987 : Nat.Prime 1402502987 :=
  certified_prime (a:=2) (f:=[(2, 1), (701251493, 1)]) (.cons p2 (.cons p701251493 .nil)) (by decide +kernel)
private theorem row9361 : Covered 9361 9362 :=
  one (certified_pair (j:=9361) (d:=489) p1402502009 p1402502987 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1402802081 : Nat.Prime 1402802081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (31, 1), (151, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p151 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p384751 : Nat.Prime 384751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1402802147 : Nat.Prime 1402802147 :=
  certified_prime (a:=2) (f:=[(2, 1), (1823, 1), (384751, 1)]) (.cons p2 (.cons p1823 (.cons p384751 .nil))) (by decide +kernel)
private theorem row9362 : Covered 9362 9363 :=
  one (certified_pair (j:=9362) (d:=33) p1402802081 p1402802147 (by decide +kernel))
private theorem p233850251 : Nat.Prime 233850251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (467, 1), (2003, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p1403101507 : Nat.Prime 1403101507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (233850251, 1)]) (.cons p2 (.cons p3 (.cons p233850251 .nil))) (by decide +kernel)
private theorem p21557 : Nat.Prime 21557 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (317, 1)]) (.cons p2 (.cons p17 (.cons p317 .nil))) (by decide +kernel)
private theorem p1403102017 : Nat.Prime 1403102017 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (113, 1), (21557, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p21557 .nil)))) (by decide +kernel)
private theorem row9363 : Covered 9363 9364 :=
  one (certified_pair (j:=9363) (d:=255) p1403101507 p1403102017 (by decide +kernel))
private theorem p9733 : Nat.Prime 9733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p811 .nil))) (by decide +kernel)
private theorem p14419 : Nat.Prime 14419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1403401271 : Nat.Prime 1403401271 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (9733, 1), (14419, 1)]) (.cons p2 (.cons p5 (.cons p9733 (.cons p14419 .nil)))) (by decide +kernel)
private theorem p349801 : Nat.Prime 349801 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1403401613 : Nat.Prime 1403401613 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (59, 1), (349801, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p349801 .nil)))) (by decide +kernel)
private theorem row9364 : Covered 9364 9365 :=
  one (certified_pair (j:=9364) (d:=171) p1403401271 p1403401613 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p474223 : Nat.Prime 474223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (1613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p1896893 : Nat.Prime 1896893 :=
  certified_prime (a:=2) (f:=[(2, 2), (474223, 1)]) (.cons p2 (.cons p474223 .nil)) (by decide +kernel)
private theorem p1403700821 : Nat.Prime 1403700821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (1896893, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1896893 .nil)))) (by decide +kernel)
private theorem p1724449 : Nat.Prime 1724449 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (11, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p1403701487 : Nat.Prime 1403701487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (1724449, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1724449 .nil)))) (by decide +kernel)
private theorem row9365 : Covered 9365 9366 :=
  one (certified_pair (j:=9365) (d:=333) p1403700821 p1403701487 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p1404000733 : Nat.Prime 1404000733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (479, 1), (5197, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p479 (.cons p5197 .nil))))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p345133 : Nat.Prime 345133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (9587, 1)]) (.cons p2 (.cons p3 (.cons p9587 .nil))) (by decide +kernel)
private theorem p78000059 : Nat.Prime 78000059 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (345133, 1)]) (.cons p2 (.cons p113 (.cons p345133 .nil))) (by decide +kernel)
private theorem p1404001063 : Nat.Prime 1404001063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (78000059, 1)]) (.cons p2 (.cons p3 (.cons p78000059 .nil))) (by decide +kernel)
private theorem row9366 : Covered 9366 9367 :=
  one (certified_pair (j:=9366) (d:=165) p1404000733 p1404001063 (by decide +kernel))
private theorem p509543 : Nat.Prime 509543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1404300509 : Nat.Prime 1404300509 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (53, 1), (509543, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p509543 .nil)))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p654991 : Nat.Prime 654991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3119 .nil))))) (by decide +kernel)
private theorem p10479857 : Nat.Prime 10479857 :=
  certified_prime (a:=3) (f:=[(2, 4), (654991, 1)]) (.cons p2 (.cons p654991 .nil)) (by decide +kernel)
private theorem p1404300839 : Nat.Prime 1404300839 :=
  certified_prime (a:=7) (f:=[(2, 1), (67, 1), (10479857, 1)]) (.cons p2 (.cons p67 (.cons p10479857 .nil))) (by decide +kernel)
private theorem row9367 : Covered 9367 9368 :=
  one (certified_pair (j:=9367) (d:=165) p1404300509 p1404300839 (by decide +kernel))
private theorem p162269 : Nat.Prime 162269 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (359, 1)]) (.cons p2 (.cons p113 (.cons p359 .nil))) (by decide +kernel)
private theorem p702300233 : Nat.Prime 702300233 :=
  certified_prime (a:=3) (f:=[(2, 3), (541, 1), (162269, 1)]) (.cons p2 (.cons p541 (.cons p162269 .nil))) (by decide +kernel)
private theorem p1404600467 : Nat.Prime 1404600467 :=
  certified_prime (a:=2) (f:=[(2, 1), (702300233, 1)]) (.cons p2 (.cons p702300233 .nil)) (by decide +kernel)
private theorem p6752887 : Nat.Prime 6752887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (103, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p223 .nil))))) (by decide +kernel)
private theorem p1404600497 : Nat.Prime 1404600497 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (6752887, 1)]) (.cons p2 (.cons p13 (.cons p6752887 .nil))) (by decide +kernel)
private theorem row9368 : Covered 9368 9369 :=
  one (certified_pair (j:=9368) (d:=15) p1404600467 p1404600497 (by decide +kernel))
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p1404900151 : Nat.Prime 1404900151 :=
  certified_prime (a:=30) (f:=[(2, 1), (3, 1), (5, 2), (53, 1), (61, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p61 (.cons p2897 .nil)))))) (by decide +kernel)
private theorem p731719 : Nat.Prime 731719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (53, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p59 .nil))))) (by decide +kernel)
private theorem p117075041 : Nat.Prime 117075041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (731719, 1)]) (.cons p2 (.cons p5 (.cons p731719 .nil))) (by decide +kernel)
private theorem p1404900493 : Nat.Prime 1404900493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (117075041, 1)]) (.cons p2 (.cons p3 (.cons p117075041 .nil))) (by decide +kernel)
private theorem row9369 : Covered 9369 9370 :=
  one (certified_pair (j:=9369) (d:=171) p1404900151 p1404900493 (by decide +kernel))
private theorem p52511 : Nat.Prime 52511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p89 .nil)))) (by decide +kernel)
private theorem p315067 : Nat.Prime 315067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (52511, 1)]) (.cons p2 (.cons p3 (.cons p52511 .nil))) (by decide +kernel)
private theorem p3150671 : Nat.Prime 3150671 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (315067, 1)]) (.cons p2 (.cons p5 (.cons p315067 .nil))) (by decide +kernel)
private theorem p1405199267 : Nat.Prime 1405199267 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (3150671, 1)]) (.cons p2 (.cons p223 (.cons p3150671 .nil))) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p58943 : Nat.Prime 58943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (2267, 1)]) (.cons p2 (.cons p13 (.cons p2267 .nil))) (by decide +kernel)
private theorem p1405201121 : Nat.Prime 1405201121 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (149, 1), (58943, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p58943 .nil)))) (by decide +kernel)
private theorem row9370 : Covered 9370 9371 :=
  one (certified_pair (j:=9370) (d:=927) p1405199267 p1405201121 (by decide +kernel))
private theorem p1619239 : Nat.Prime 1619239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (401, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p673 .nil)))) (by decide +kernel)
private theorem p1405499453 : Nat.Prime 1405499453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (1619239, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1619239 .nil)))) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p2500891 : Nat.Prime 2500891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11909 .nil))))) (by decide +kernel)
private theorem p1405500743 : Nat.Prime 1405500743 :=
  certified_prime (a:=5) (f:=[(2, 1), (281, 1), (2500891, 1)]) (.cons p2 (.cons p281 (.cons p2500891 .nil))) (by decide +kernel)
private theorem row9371 : Covered 9371 9372 :=
  one (certified_pair (j:=9371) (d:=645) p1405499453 p1405500743 (by decide +kernel))
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p1405799827 : Nat.Prime 1405799827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (467, 1), (4871, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p467 (.cons p4871 .nil))))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p1405800241 : Nat.Prime 1405800241 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (107, 1), (4211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p107 (.cons p4211 .nil)))))) (by decide +kernel)
private theorem row9372 : Covered 9372 9373 :=
  one (certified_pair (j:=9372) (d:=207) p1405799827 p1405800241 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p27040381 : Nat.Prime 27040381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (271, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 (.cons p1663 .nil))))) (by decide +kernel)
private theorem p1406099813 : Nat.Prime 1406099813 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (27040381, 1)]) (.cons p2 (.cons p13 (.cons p27040381 .nil))) (by decide +kernel)
private theorem p95393 : Nat.Prime 95393 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (271, 1)]) (.cons p2 (.cons p11 (.cons p271 .nil))) (by decide +kernel)
private theorem p190787 : Nat.Prime 190787 :=
  certified_prime (a:=2) (f:=[(2, 1), (95393, 1)]) (.cons p2 (.cons p95393 .nil)) (by decide +kernel)
private theorem p1406100191 : Nat.Prime 1406100191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (67, 1), (190787, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p190787 .nil))))) (by decide +kernel)
private theorem row9373 : Covered 9373 9374 :=
  one (certified_pair (j:=9373) (d:=189) p1406099813 p1406100191 (by decide +kernel))
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p41364703 : Nat.Prime 41364703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (107, 1), (7159, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p7159 .nil)))) (by decide +kernel)
private theorem p1406399903 : Nat.Prime 1406399903 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (41364703, 1)]) (.cons p2 (.cons p17 (.cons p41364703 .nil))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p1406400101 : Nat.Prime 1406400101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (601, 1), (3343, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 (.cons p3343 .nil))))) (by decide +kernel)
private theorem row9374 : Covered 9374 9375 :=
  one (certified_pair (j:=9374) (d:=99) p1406399903 p1406400101 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p460609 : Nat.Prime 460609 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p2399 .nil))) (by decide +kernel)
private theorem p1406699887 : Nat.Prime 1406699887 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (509, 1), (460609, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p460609 .nil)))) (by decide +kernel)
private theorem p1406700181 : Nat.Prime 1406700181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (89, 1), (277, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p277 (.cons p317 .nil)))))) (by decide +kernel)
private theorem row9375 : Covered 9375 9376 :=
  one (certified_pair (j:=9375) (d:=147) p1406699887 p1406700181 (by decide +kernel))
private theorem p24841 : Nat.Prime 24841 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p298093 : Nat.Prime 298093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (24841, 1)]) (.cons p2 (.cons p3 (.cons p24841 .nil))) (by decide +kernel)
private theorem p2980931 : Nat.Prime 2980931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (298093, 1)]) (.cons p2 (.cons p5 (.cons p298093 .nil))) (by decide +kernel)
private theorem p5961863 : Nat.Prime 5961863 :=
  certified_prime (a:=5) (f:=[(2, 1), (2980931, 1)]) (.cons p2 (.cons p2980931 .nil)) (by decide +kernel)
private theorem p1406999669 : Nat.Prime 1406999669 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (5961863, 1)]) (.cons p2 (.cons p59 (.cons p5961863 .nil))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p17158543 : Nat.Prime 17158543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (149, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p1407000527 : Nat.Prime 1407000527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (17158543, 1)]) (.cons p2 (.cons p41 (.cons p17158543 .nil))) (by decide +kernel)
private theorem row9376 : Covered 9376 9377 :=
  one (certified_pair (j:=9376) (d:=429) p1406999669 p1407000527 (by decide +kernel))
private theorem p13276411 : Nat.Prime 13276411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (191, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p191 (.cons p331 .nil)))))) (by decide +kernel)
private theorem p1407299567 : Nat.Prime 1407299567 :=
  certified_prime (a:=7) (f:=[(2, 1), (53, 1), (13276411, 1)]) (.cons p2 (.cons p53 (.cons p13276411 .nil))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p70365041 : Nat.Prime 70365041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (31, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p1669 .nil))))) (by decide +kernel)
private theorem p1407300821 : Nat.Prime 1407300821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (70365041, 1)]) (.cons p2 (.cons p5 (.cons p70365041 .nil))) (by decide +kernel)
private theorem row9377 : Covered 9377 9378 :=
  one (certified_pair (j:=9377) (d:=627) p1407299567 p1407300821 (by decide +kernel))
private theorem p1407600277 : Nat.Prime 1407600277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (71, 1), (109, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 (.cons p109 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p130261 : Nat.Prime 130261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p167 .nil))))) (by decide +kernel)
private theorem p1407600367 : Nat.Prime 1407600367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1801, 1), (130261, 1)]) (.cons p2 (.cons p3 (.cons p1801 (.cons p130261 .nil)))) (by decide +kernel)
private theorem row9378 : Covered 9378 9379 :=
  one (certified_pair (j:=9378) (d:=45) p1407600277 p1407600367 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p1407900401 : Nat.Prime 1407900401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (1307, 1), (2693, 1)]) (.cons p2 (.cons p5 (.cons p1307 (.cons p2693 .nil)))) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p94111 : Nat.Prime 94111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p703950281 : Nat.Prime 703950281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (17, 1), (94111, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p94111 .nil))))) (by decide +kernel)
private theorem p1407900563 : Nat.Prime 1407900563 :=
  certified_prime (a:=2) (f:=[(2, 1), (703950281, 1)]) (.cons p2 (.cons p703950281 .nil)) (by decide +kernel)
private theorem row9379 : Covered 9379 9380 :=
  one (certified_pair (j:=9379) (d:=81) p1407900401 p1407900563 (by decide +kernel))
private theorem p32573 : Nat.Prime 32573 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (479, 1)]) (.cons p2 (.cons p17 (.cons p479 .nil))) (by decide +kernel)
private theorem p456023 : Nat.Prime 456023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (32573, 1)]) (.cons p2 (.cons p7 (.cons p32573 .nil))) (by decide +kernel)
private theorem p912047 : Nat.Prime 912047 :=
  certified_prime (a:=5) (f:=[(2, 1), (456023, 1)]) (.cons p2 (.cons p456023 .nil)) (by decide +kernel)
private theorem p1408200569 : Nat.Prime 1408200569 :=
  certified_prime (a:=3) (f:=[(2, 3), (193, 1), (912047, 1)]) (.cons p2 (.cons p193 (.cons p912047 .nil))) (by decide +kernel)
private theorem p45341 : Nat.Prime 45341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2267, 1)]) (.cons p2 (.cons p5 (.cons p2267 .nil))) (by decide +kernel)
private theorem p1408200779 : Nat.Prime 1408200779 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (293, 1), (45341, 1)]) (.cons p2 (.cons p53 (.cons p293 (.cons p45341 .nil)))) (by decide +kernel)
private theorem row9380 : Covered 9380 9381 :=
  one (certified_pair (j:=9380) (d:=105) p1408200569 p1408200779 (by decide +kernel))
private theorem p19562509 : Nat.Prime 19562509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (149, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p521 .nil))))) (by decide +kernel)
private theorem p1408500649 : Nat.Prime 1408500649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (19562509, 1)]) (.cons p2 (.cons p3 (.cons p19562509 .nil))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p1408501147 : Nat.Prime 1408501147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (4057, 1), (4451, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4057 (.cons p4451 .nil))))) (by decide +kernel)
private theorem row9381 : Covered 9381 9382 :=
  one (certified_pair (j:=9381) (d:=249) p1408500649 p1408501147 (by decide +kernel))
private theorem p50314321 : Nat.Prime 50314321 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (67, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p1408800989 : Nat.Prime 1408800989 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (50314321, 1)]) (.cons p2 (.cons p7 (.cons p50314321 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1722251 : Nat.Prime 1722251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (83, 2)]) (.cons p2 (.cons p5 (.cons p83 .nil))) (by decide +kernel)
private theorem p1408801319 : Nat.Prime 1408801319 :=
  certified_prime (a:=7) (f:=[(2, 1), (409, 1), (1722251, 1)]) (.cons p2 (.cons p409 (.cons p1722251 .nil))) (by decide +kernel)
private theorem row9382 : Covered 9382 9383 :=
  one (certified_pair (j:=9382) (d:=165) p1408800989 p1408801319 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p374761 : Nat.Prime 374761 :=
  certified_prime (a:=47) (f:=[(2, 3), (3, 3), (5, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p1409101361 : Nat.Prime 1409101361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (374761, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p374761 .nil)))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p34591 : Nat.Prime 34591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p553457 : Nat.Prime 553457 :=
  certified_prime (a:=3) (f:=[(2, 4), (34591, 1)]) (.cons p2 (.cons p34591 .nil)) (by decide +kernel)
private theorem p1409101523 : Nat.Prime 1409101523 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (67, 1), (553457, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p553457 .nil)))) (by decide +kernel)
private theorem row9383 : Covered 9383 9384 :=
  one (certified_pair (j:=9383) (d:=81) p1409101361 p1409101523 (by decide +kernel))
private theorem p1409401471 : Nat.Prime 1409401471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (101, 1), (461, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p461 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1409402053 : Nat.Prime 1409402053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1699, 1), (7681, 1)]) (.cons p2 (.cons p3 (.cons p1699 (.cons p7681 .nil)))) (by decide +kernel)
private theorem row9384 : Covered 9384 9385 :=
  one (certified_pair (j:=9384) (d:=291) p1409401471 p1409402053 (by decide +kernel))
private theorem p11719 : Nat.Prime 11719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1409701949 : Nat.Prime 1409701949 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (61, 1), (11719, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p61 (.cons p11719 .nil))))) (by decide +kernel)
private theorem p17881 : Nat.Prime 17881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p19709 : Nat.Prime 19709 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (379, 1)]) (.cons p2 (.cons p13 (.cons p379 .nil))) (by decide +kernel)
private theorem p39419 : Nat.Prime 39419 :=
  certified_prime (a:=2) (f:=[(2, 1), (19709, 1)]) (.cons p2 (.cons p19709 .nil)) (by decide +kernel)
private theorem p1409702279 : Nat.Prime 1409702279 :=
  certified_prime (a:=13) (f:=[(2, 1), (17881, 1), (39419, 1)]) (.cons p2 (.cons p17881 (.cons p39419 .nil))) (by decide +kernel)
private theorem row9385 : Covered 9385 9386 :=
  one (certified_pair (j:=9385) (d:=165) p1409701949 p1409702279 (by decide +kernel))
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p56663 : Nat.Prime 56663 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (691, 1)]) (.cons p2 (.cons p41 (.cons p691 .nil))) (by decide +kernel)
private theorem p1410002093 : Nat.Prime 1410002093 :=
  certified_prime (a:=2) (f:=[(2, 2), (6221, 1), (56663, 1)]) (.cons p2 (.cons p6221 (.cons p56663 .nil))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p1410002903 : Nat.Prime 1410002903 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (11, 1), (23, 1), (79, 1), (5039, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p79 (.cons p5039 .nil)))))) (by decide +kernel)
private theorem row9386 : Covered 9386 9387 :=
  one (certified_pair (j:=9386) (d:=405) p1410002093 p1410002903 (by decide +kernel))
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p1410302419 : Nat.Prime 1410302419 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (1103, 1), (4349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1103 (.cons p4349 .nil))))) (by decide +kernel)
private theorem p1410303409 : Nat.Prime 1410303409 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (17, 1), (29, 1), (61, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p61 (.cons p977 .nil)))))) (by decide +kernel)
private theorem row9387 : Covered 9387 9388 :=
  one (certified_pair (j:=9387) (d:=495) p1410302419 p1410303409 (by decide +kernel))
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p36767 : Nat.Prime 36767 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (593, 1)]) (.cons p2 (.cons p31 (.cons p593 .nil))) (by decide +kernel)
private theorem p1410602723 : Nat.Prime 1410602723 :=
  certified_prime (a:=2) (f:=[(2, 1), (19183, 1), (36767, 1)]) (.cons p2 (.cons p19183 (.cons p36767 .nil))) (by decide +kernel)
private theorem p27127 : Nat.Prime 27127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1410604001 : Nat.Prime 1410604001 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 3), (13, 1), (27127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p27127 .nil)))) (by decide +kernel)
private theorem row9388 : Covered 9388 9389 :=
  one (certified_pair (j:=9388) (d:=639) p1410602723 p1410604001 (by decide +kernel))
private theorem p27132733 : Nat.Prime 27132733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (11, 1), (23, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p331 .nil))))) (by decide +kernel)
private theorem p1410902117 : Nat.Prime 1410902117 :=
  certified_prime (a:=5) (f:=[(2, 2), (13, 1), (27132733, 1)]) (.cons p2 (.cons p13 (.cons p27132733 .nil))) (by decide +kernel)
private theorem p563011 : Nat.Prime 563011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p383 .nil))))) (by decide +kernel)
private theorem p1410905567 : Nat.Prime 1410905567 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (179, 1), (563011, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p563011 .nil)))) (by decide +kernel)
private theorem row9389 : Covered 9389 9390 :=
  one (certified_pair (j:=9389) (d:=1725) p1410902117 p1410905567 (by decide +kernel))
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p55603 : Nat.Prime 55603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3089, 1)]) (.cons p2 (.cons p3 (.cons p3089 .nil))) (by decide +kernel)
private theorem p1411204141 : Nat.Prime 1411204141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (47, 1), (55603, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p55603 .nil))))) (by decide +kernel)
private theorem p451441 : Nat.Prime 451441 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 3), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1411204567 : Nat.Prime 1411204567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (521, 1), (451441, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p451441 .nil)))) (by decide +kernel)
private theorem row9390 : Covered 9390 9391 :=
  one (certified_pair (j:=9390) (d:=213) p1411204141 p1411204567 (by decide +kernel))
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p37144859 : Nat.Prime 37144859 :=
  certified_prime (a:=2) (f:=[(2, 1), (2879, 1), (6451, 1)]) (.cons p2 (.cons p2879 (.cons p6451 .nil))) (by decide +kernel)
private theorem p1411504643 : Nat.Prime 1411504643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (37144859, 1)]) (.cons p2 (.cons p19 (.cons p37144859 .nil))) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1411505153 : Nat.Prime 1411505153 :=
  certified_prime (a:=3) (f:=[(2, 10), (379, 1), (3637, 1)]) (.cons p2 (.cons p379 (.cons p3637 .nil))) (by decide +kernel)
private theorem row9391 : Covered 9391 9392 :=
  one (certified_pair (j:=9391) (d:=255) p1411504643 p1411505153 (by decide +kernel))
private theorem p121081 : Nat.Prime 121081 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p2663783 : Nat.Prime 2663783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (121081, 1)]) (.cons p2 (.cons p11 (.cons p121081 .nil))) (by decide +kernel)
private theorem p1411804991 : Nat.Prime 1411804991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (2663783, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p2663783 .nil)))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1411805957 : Nat.Prime 1411805957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (241, 1), (4591, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p241 (.cons p4591 .nil))))) (by decide +kernel)
private theorem row9392 : Covered 9392 9393 :=
  one (certified_pair (j:=9392) (d:=483) p1411804991 p1411805957 (by decide +kernel))
private theorem p17761 : Nat.Prime 17761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1412106067 : Nat.Prime 1412106067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (631, 1), (17761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p631 (.cons p17761 .nil))))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p194827 : Nat.Prime 194827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p1412106097 : Nat.Prime 1412106097 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (151, 1), (194827, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p194827 .nil)))) (by decide +kernel)
private theorem row9393 : Covered 9393 9394 :=
  one (certified_pair (j:=9393) (d:=15) p1412106067 p1412106097 (by decide +kernel))
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p50443069 : Nat.Prime 50443069 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (13, 1), (53, 1), (6101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p6101 .nil))))) (by decide +kernel)
private theorem p1412405933 : Nat.Prime 1412405933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (50443069, 1)]) (.cons p2 (.cons p7 (.cons p50443069 .nil))) (by decide +kernel)
private theorem p845753 : Nat.Prime 845753 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (1489, 1)]) (.cons p2 (.cons p71 (.cons p1489 .nil))) (by decide +kernel)
private theorem p1412407511 : Nat.Prime 1412407511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (167, 1), (845753, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p845753 .nil)))) (by decide +kernel)
private theorem row9394 : Covered 9394 9395 :=
  one (certified_pair (j:=9394) (d:=789) p1412405933 p1412407511 (by decide +kernel))
private theorem p615827 : Nat.Prime 615827 :=
  certified_prime (a:=2) (f:=[(2, 1), (367, 1), (839, 1)]) (.cons p2 (.cons p367 (.cons p839 .nil))) (by decide +kernel)
private theorem p1412707139 : Nat.Prime 1412707139 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (37, 1), (615827, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p615827 .nil)))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p1412707649 : Nat.Prime 1412707649 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (457, 1), (4391, 1)]) (.cons p2 (.cons p11 (.cons p457 (.cons p4391 .nil)))) (by decide +kernel)
private theorem row9395 : Covered 9395 9396 :=
  one (certified_pair (j:=9395) (d:=255) p1412707139 p1412707649 (by decide +kernel))
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p21409211 : Nat.Prime 21409211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (229, 1), (9349, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p9349 .nil)))) (by decide +kernel)
private theorem p1413007927 : Nat.Prime 1413007927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (21409211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p21409211 .nil)))) (by decide +kernel)
private theorem p1413008269 : Nat.Prime 1413008269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (83, 1), (389, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p389 (.cons p521 .nil)))))) (by decide +kernel)
private theorem row9396 : Covered 9396 9397 :=
  one (certified_pair (j:=9396) (d:=171) p1413007927 p1413008269 (by decide +kernel))
private theorem p406123 : Nat.Prime 406123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p599 .nil)))) (by decide +kernel)
private theorem p2436739 : Nat.Prime 2436739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (406123, 1)]) (.cons p2 (.cons p3 (.cons p406123 .nil))) (by decide +kernel)
private theorem p1413308621 : Nat.Prime 1413308621 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (29, 1), (2436739, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p2436739 .nil)))) (by decide +kernel)
private theorem p1413309047 : Nat.Prime 1413309047 :=
  certified_prime (a:=5) (f:=[(2, 1), (359, 2), (5483, 1)]) (.cons p2 (.cons p359 (.cons p5483 .nil))) (by decide +kernel)
private theorem row9397 : Covered 9397 9398 :=
  one (certified_pair (j:=9397) (d:=213) p1413308621 p1413309047 (by decide +kernel))
private theorem p7440049 : Nat.Prime 7440049 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (7, 1), (11, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1413609311 : Nat.Prime 1413609311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (7440049, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p7440049 .nil)))) (by decide +kernel)
private theorem p41017 : Nat.Prime 41017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p353402473 : Nat.Prime 353402473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (359, 1), (41017, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p41017 .nil)))) (by decide +kernel)
private theorem p1413609893 : Nat.Prime 1413609893 :=
  certified_prime (a:=2) (f:=[(2, 2), (353402473, 1)]) (.cons p2 (.cons p353402473 .nil)) (by decide +kernel)
private theorem row9398 : Covered 9398 9399 :=
  one (certified_pair (j:=9398) (d:=291) p1413609311 p1413609893 (by decide +kernel))
private theorem p120847 : Nat.Prime 120847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p3625411 : Nat.Prime 3625411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (120847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p120847 .nil)))) (by decide +kernel)
private theorem p1413910291 : Nat.Prime 1413910291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (3625411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p3625411 .nil))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1413910513 : Nat.Prime 1413910513 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 3), (7, 1), (499, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 (.cons p937 .nil))))) (by decide +kernel)
private theorem row9399 : Covered 9399 9400 :=
  one (certified_pair (j:=9399) (d:=111) p1413910291 p1413910513 (by decide +kernel))
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p65123 : Nat.Prime 65123 :=
  certified_prime (a:=2) (f:=[(2, 1), (32561, 1)]) (.cons p2 (.cons p32561 .nil)) (by decide +kernel)
private theorem p1414211069 : Nat.Prime 1414211069 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (89, 1), (65123, 1)]) (.cons p2 (.cons p61 (.cons p89 (.cons p65123 .nil)))) (by decide +kernel)
private theorem p7883 : Nat.Prime 7883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p563 .nil))) (by decide +kernel)
private theorem p1182451 : Nat.Prime 1182451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7883 .nil)))) (by decide +kernel)
private theorem p707105699 : Nat.Prime 707105699 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (1182451, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p1182451 .nil)))) (by decide +kernel)
private theorem p1414211399 : Nat.Prime 1414211399 :=
  certified_prime (a:=17) (f:=[(2, 1), (707105699, 1)]) (.cons p2 (.cons p707105699 .nil)) (by decide +kernel)
private theorem row9400 : Covered 9400 9401 :=
  one (certified_pair (j:=9400) (d:=165) p1414211069 p1414211399 (by decide +kernel))
private theorem p17183 : Nat.Prime 17183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p206197 : Nat.Prime 206197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17183, 1)]) (.cons p2 (.cons p3 (.cons p17183 .nil))) (by decide +kernel)
private theorem p14433791 : Nat.Prime 14433791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (206197, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p206197 .nil)))) (by decide +kernel)
private theorem p1414511519 : Nat.Prime 1414511519 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 2), (14433791, 1)]) (.cons p2 (.cons p7 (.cons p14433791 .nil))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p205957 : Nat.Prime 205957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p1414512677 : Nat.Prime 1414512677 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (101, 1), (205957, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p205957 .nil)))) (by decide +kernel)
private theorem row9401 : Covered 9401 9402 :=
  one (certified_pair (j:=9401) (d:=579) p1414511519 p1414512677 (by decide +kernel))
private theorem p906931 : Nat.Prime 906931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (3359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3359 .nil)))) (by decide +kernel)
private theorem p9069311 : Nat.Prime 9069311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (906931, 1)]) (.cons p2 (.cons p5 (.cons p906931 .nil))) (by decide +kernel)
private theorem p1414812517 : Nat.Prime 1414812517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (9069311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9069311 .nil)))) (by decide +kernel)
private theorem p6737207 : Nat.Prime 6737207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 4), (23, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1414813471 : Nat.Prime 1414813471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (6737207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6737207 .nil))))) (by decide +kernel)
private theorem row9402 : Covered 9402 9403 :=
  one (certified_pair (j:=9402) (d:=477) p1414812517 p1414813471 (by decide +kernel))
private theorem p113209 : Nat.Prime 113209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (53, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1132091 : Nat.Prime 1132091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (113209, 1)]) (.cons p2 (.cons p5 (.cons p113209 .nil))) (by decide +kernel)
private theorem p1415113751 : Nat.Prime 1415113751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (1132091, 1)]) (.cons p2 (.cons p5 (.cons p1132091 .nil))) (by decide +kernel)
private theorem p50539789 : Nat.Prime 50539789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (13, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1415114093 : Nat.Prime 1415114093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (50539789, 1)]) (.cons p2 (.cons p7 (.cons p50539789 .nil))) (by decide +kernel)
private theorem row9403 : Covered 9403 9404 :=
  one (certified_pair (j:=9403) (d:=171) p1415113751 p1415114093 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p141541483 : Nat.Prime 141541483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (71, 1), (6269, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 (.cons p6269 .nil))))) (by decide +kernel)
private theorem p1415414831 : Nat.Prime 1415414831 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (141541483, 1)]) (.cons p2 (.cons p5 (.cons p141541483 .nil))) (by decide +kernel)
private theorem p29179 : Nat.Prime 29179 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (1621, 1)]) (.cons p2 (.cons p3 (.cons p1621 .nil))) (by decide +kernel)
private theorem p1415414933 : Nat.Prime 1415414933 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (181, 1), (29179, 1)]) (.cons p2 (.cons p67 (.cons p181 (.cons p29179 .nil)))) (by decide +kernel)
private theorem row9404 : Covered 9404 9405 :=
  one (certified_pair (j:=9404) (d:=51) p1415414831 p1415414933 (by decide +kernel))
private theorem p1415715841 : Nat.Prime 1415715841 :=
  certified_prime (a:=23) (f:=[(2, 10), (3, 3), (5, 1), (7, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p21450241 : Nat.Prime 21450241 :=
  certified_prime (a:=13) (f:=[(2, 9), (3, 2), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1415715907 : Nat.Prime 1415715907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (21450241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p21450241 .nil)))) (by decide +kernel)
private theorem row9405 : Covered 9405 9406 :=
  one (certified_pair (j:=9405) (d:=33) p1415715841 p1415715907 (by decide +kernel))
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p234673 : Nat.Prime 234673 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (4889, 1)]) (.cons p2 (.cons p3 (.cons p4889 .nil))) (by decide +kernel)
private theorem p1416016883 : Nat.Prime 1416016883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (431, 1), (234673, 1)]) (.cons p2 (.cons p7 (.cons p431 (.cons p234673 .nil)))) (by decide +kernel)
private theorem p1416016913 : Nat.Prime 1416016913 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (157, 1), (9241, 1)]) (.cons p2 (.cons p61 (.cons p157 (.cons p9241 .nil)))) (by decide +kernel)
private theorem row9406 : Covered 9406 9407 :=
  one (certified_pair (j:=9406) (d:=15) p1416016883 p1416016913 (by decide +kernel))
private theorem p88519831 : Nat.Prime 88519831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (269, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p269 (.cons p1567 .nil)))))) (by decide +kernel)
private theorem p1416317297 : Nat.Prime 1416317297 :=
  certified_prime (a:=3) (f:=[(2, 4), (88519831, 1)]) (.cons p2 (.cons p88519831 .nil)) (by decide +kernel)
private theorem p879701 : Nat.Prime 879701 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (19, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p463 .nil)))) (by decide +kernel)
private theorem p1416318611 : Nat.Prime 1416318611 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (879701, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p879701 .nil))))) (by decide +kernel)
private theorem row9407 : Covered 9407 9408 :=
  one (certified_pair (j:=9407) (d:=657) p1416317297 p1416318611 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p1416619021 : Nat.Prime 1416619021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (73, 1), (503, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p503 (.cons p643 .nil)))))) (by decide +kernel)
private theorem p4142161 : Nat.Prime 4142161 :=
  certified_prime (a:=46) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p523 .nil))))) (by decide +kernel)
private theorem p1416619063 : Nat.Prime 1416619063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (4142161, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4142161 .nil)))) (by decide +kernel)
private theorem row9408 : Covered 9408 9409 :=
  one (certified_pair (j:=9408) (d:=21) p1416619021 p1416619063 (by decide +kernel))
private theorem p1041853 : Nat.Prime 1041853 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (79, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p157 .nil))))) (by decide +kernel)
private theorem p1416920081 : Nat.Prime 1416920081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (1041853, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1041853 .nil)))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p17711503 : Nat.Prime 17711503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (941, 1), (3137, 1)]) (.cons p2 (.cons p3 (.cons p941 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p708460121 : Nat.Prime 708460121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17711503, 1)]) (.cons p2 (.cons p5 (.cons p17711503 .nil))) (by decide +kernel)
private theorem p1416920243 : Nat.Prime 1416920243 :=
  certified_prime (a:=2) (f:=[(2, 1), (708460121, 1)]) (.cons p2 (.cons p708460121 .nil)) (by decide +kernel)
private theorem row9409 : Covered 9409 9410 :=
  one (certified_pair (j:=9409) (d:=81) p1416920081 p1416920243 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1417221287 : Nat.Prime 1417221287 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (19, 1), (37, 1), (4561, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p19 (.cons p37 (.cons p4561 .nil)))))) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p13859 : Nat.Prime 13859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p13 (.cons p41 .nil))) (by decide +kernel)
private theorem p1417221341 : Nat.Prime 1417221341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (5113, 1), (13859, 1)]) (.cons p2 (.cons p5 (.cons p5113 (.cons p13859 .nil)))) (by decide +kernel)
private theorem row9410 : Covered 9410 9411 :=
  one (certified_pair (j:=9410) (d:=27) p1417221287 p1417221341 (by decide +kernel))
private theorem p238159 : Nat.Prime 238159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (101, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1417522369 : Nat.Prime 1417522369 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 1), (31, 1), (238159, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p238159 .nil)))) (by decide +kernel)
private theorem p106277 : Nat.Prime 106277 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 2)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1417522627 : Nat.Prime 1417522627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (19, 1), (106277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p106277 .nil))))) (by decide +kernel)
private theorem row9411 : Covered 9411 9412 :=
  one (certified_pair (j:=9411) (d:=129) p1417522369 p1417522627 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1417823639 : Nat.Prime 1417823639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (23, 1), (613, 1), (653, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p613 (.cons p653 .nil)))))) (by decide +kernel)
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p8645267 : Nat.Prime 8645267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (19, 1), (4643, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p4643 .nil)))) (by decide +kernel)
private theorem p1417823789 : Nat.Prime 1417823789 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (8645267, 1)]) (.cons p2 (.cons p41 (.cons p8645267 .nil))) (by decide +kernel)
private theorem row9412 : Covered 9412 9413 :=
  one (certified_pair (j:=9412) (d:=75) p1417823639 p1417823789 (by decide +kernel))
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p101294579 : Nat.Prime 101294579 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (97, 1), (6781, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 (.cons p6781 .nil))))) (by decide +kernel)
private theorem p1418124107 : Nat.Prime 1418124107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101294579, 1)]) (.cons p2 (.cons p7 (.cons p101294579 .nil))) (by decide +kernel)
private theorem p7591 : Nat.Prime 7591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p318823 : Nat.Prime 318823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (7591, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7591 .nil)))) (by decide +kernel)
private theorem p1275293 : Nat.Prime 1275293 :=
  certified_prime (a:=2) (f:=[(2, 2), (318823, 1)]) (.cons p2 (.cons p318823 .nil)) (by decide +kernel)
private theorem p1418125817 : Nat.Prime 1418125817 :=
  certified_prime (a:=3) (f:=[(2, 3), (139, 1), (1275293, 1)]) (.cons p2 (.cons p139 (.cons p1275293 .nil))) (by decide +kernel)
private theorem row9413 : Covered 9413 9414 :=
  one (certified_pair (j:=9413) (d:=855) p1418124107 p1418125817 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3283393 : Nat.Prime 3283393 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p349 .nil)))) (by decide +kernel)
private theorem p1418425777 : Nat.Prime 1418425777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (3283393, 1)]) (.cons p2 (.cons p3 (.cons p3283393 .nil))) (by decide +kernel)
private theorem p76259 : Nat.Prime 76259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p419 .nil)))) (by decide +kernel)
private theorem p152519 : Nat.Prime 152519 :=
  certified_prime (a:=11) (f:=[(2, 1), (76259, 1)]) (.cons p2 (.cons p76259 .nil)) (by decide +kernel)
private theorem p236404451 : Nat.Prime 236404451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (31, 1), (152519, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p152519 .nil)))) (by decide +kernel)
private theorem p1418426707 : Nat.Prime 1418426707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (236404451, 1)]) (.cons p2 (.cons p3 (.cons p236404451 .nil))) (by decide +kernel)
private theorem row9414 : Covered 9414 9415 :=
  one (certified_pair (j:=9414) (d:=465) p1418425777 p1418426707 (by decide +kernel))
private theorem p38873 : Nat.Prime 38873 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (113, 1)]) (.cons p2 (.cons p43 (.cons p113 .nil))) (by decide +kernel)
private theorem p77747 : Nat.Prime 77747 :=
  certified_prime (a:=2) (f:=[(2, 1), (38873, 1)]) (.cons p2 (.cons p38873 .nil)) (by decide +kernel)
private theorem p1418727257 : Nat.Prime 1418727257 :=
  certified_prime (a:=3) (f:=[(2, 3), (2281, 1), (77747, 1)]) (.cons p2 (.cons p2281 (.cons p77747 .nil))) (by decide +kernel)
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1418727851 : Nat.Prime 1418727851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1), (53, 1), (18461, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p53 (.cons p18461 .nil))))) (by decide +kernel)
private theorem row9415 : Covered 9415 9416 :=
  one (certified_pair (j:=9415) (d:=297) p1418727257 p1418727851 (by decide +kernel))
private theorem p149183 : Nat.Prime 149183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6781, 1)]) (.cons p2 (.cons p11 (.cons p6781 .nil))) (by decide +kernel)
private theorem p1419028697 : Nat.Prime 1419028697 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (41, 1), (149183, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p149183 .nil)))) (by decide +kernel)
private theorem p145303 : Nat.Prime 145303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (61, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p397 .nil)))) (by decide +kernel)
private theorem p1419029099 : Nat.Prime 1419029099 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (257, 1), (145303, 1)]) (.cons p2 (.cons p19 (.cons p257 (.cons p145303 .nil)))) (by decide +kernel)
private theorem row9416 : Covered 9416 9417 :=
  one (certified_pair (j:=9416) (d:=201) p1419028697 p1419029099 (by decide +kernel))
private theorem p7168331 : Nat.Prime 7168331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (67, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 (.cons p823 .nil))))) (by decide +kernel)
private theorem p1419329539 : Nat.Prime 1419329539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (7168331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7168331 .nil)))) (by decide +kernel)
private theorem p1419331009 : Nat.Prime 1419331009 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (19, 1), (229, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p229 (.cons p1699 .nil))))) (by decide +kernel)
private theorem row9417 : Covered 9417 9418 :=
  one (certified_pair (j:=9417) (d:=735) p1419329539 p1419331009 (by decide +kernel))
private theorem p11399 : Nat.Prime 11399 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p41 (.cons p139 .nil))) (by decide +kernel)
private theorem p709815731 : Nat.Prime 709815731 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (479, 1), (11399, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p479 (.cons p11399 .nil))))) (by decide +kernel)
private theorem p1419631463 : Nat.Prime 1419631463 :=
  certified_prime (a:=5) (f:=[(2, 1), (709815731, 1)]) (.cons p2 (.cons p709815731 .nil)) (by decide +kernel)
private theorem p2366053 : Nat.Prime 2366053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (29, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p523 .nil))))) (by decide +kernel)
private theorem p14196319 : Nat.Prime 14196319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2366053, 1)]) (.cons p2 (.cons p3 (.cons p2366053 .nil))) (by decide +kernel)
private theorem p1419631901 : Nat.Prime 1419631901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (14196319, 1)]) (.cons p2 (.cons p5 (.cons p14196319 .nil))) (by decide +kernel)
private theorem row9418 : Covered 9418 9419 :=
  one (certified_pair (j:=9418) (d:=219) p1419631463 p1419631901 (by decide +kernel))
private theorem p702937 : Nat.Prime 702937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (13, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p751 .nil)))) (by decide +kernel)
private theorem p1419932741 : Nat.Prime 1419932741 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (101, 1), (702937, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p702937 .nil)))) (by decide +kernel)
private theorem p59233 : Nat.Prime 59233 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p617 .nil))) (by decide +kernel)
private theorem p54612827 : Nat.Prime 54612827 :=
  certified_prime (a:=2) (f:=[(2, 1), (461, 1), (59233, 1)]) (.cons p2 (.cons p461 (.cons p59233 .nil))) (by decide +kernel)
private theorem p1419933503 : Nat.Prime 1419933503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (54612827, 1)]) (.cons p2 (.cons p13 (.cons p54612827 .nil))) (by decide +kernel)
private theorem row9419 : Covered 9419 9420 :=
  one (certified_pair (j:=9419) (d:=381) p1419932741 p1419933503 (by decide +kernel))
private theorem p1420234399 : Nat.Prime 1420234399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1), (113, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 (.cons p2351 .nil))))) (by decide +kernel)
private theorem p10627 : Nat.Prime 10627 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1420234789 : Nat.Prime 1420234789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (43, 1), (10627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p43 (.cons p10627 .nil)))))) (by decide +kernel)
private theorem row9420 : Covered 9420 9421 :=
  one (certified_pair (j:=9420) (d:=195) p1420234399 p1420234789 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p1574873 : Nat.Prime 1574873 :=
  certified_prime (a:=6) (f:=[(2, 3), (13, 1), (19, 1), (797, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p797 .nil)))) (by decide +kernel)
private theorem p1420535447 : Nat.Prime 1420535447 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (1574873, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p1574873 .nil)))) (by decide +kernel)
private theorem p11287 : Nat.Prime 11287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p18691273 : Nat.Prime 18691273 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1), (11287, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p11287 .nil)))) (by decide +kernel)
private theorem p1420536749 : Nat.Prime 1420536749 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (18691273, 1)]) (.cons p2 (.cons p19 (.cons p18691273 .nil))) (by decide +kernel)
private theorem row9421 : Covered 9421 9422 :=
  one (certified_pair (j:=9421) (d:=651) p1420535447 p1420536749 (by decide +kernel))
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p27767 : Nat.Prime 27767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13883, 1)]) (.cons p2 (.cons p13883 .nil)) (by decide +kernel)
private theorem p1420837391 : Nat.Prime 1420837391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (43, 1), (27767, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p43 (.cons p27767 .nil)))))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p355209469 : Nat.Prime 355209469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3109, 1), (9521, 1)]) (.cons p2 (.cons p3 (.cons p3109 (.cons p9521 .nil)))) (by decide +kernel)
private theorem p1420837877 : Nat.Prime 1420837877 :=
  certified_prime (a:=2) (f:=[(2, 2), (355209469, 1)]) (.cons p2 (.cons p355209469 .nil)) (by decide +kernel)
private theorem row9422 : Covered 9422 9423 :=
  one (certified_pair (j:=9422) (d:=243) p1420837391 p1420837877 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p1421138977 : Nat.Prime 1421138977 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (2339, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p2339 (.cons p6329 .nil)))) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1421139427 : Nat.Prime 1421139427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (4603, 1), (7351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4603 (.cons p7351 .nil))))) (by decide +kernel)
private theorem row9423 : Covered 9423 9424 :=
  one (certified_pair (j:=9423) (d:=225) p1421138977 p1421139427 (by decide +kernel))
private theorem p101531483 : Nat.Prime 101531483 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (281, 1), (1069, 1)]) (.cons p2 (.cons p13 (.cons p281 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p1421440763 : Nat.Prime 1421440763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101531483, 1)]) (.cons p2 (.cons p7 (.cons p101531483 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1421440841 : Nat.Prime 1421440841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (661, 1), (1453, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p661 (.cons p1453 .nil))))) (by decide +kernel)
private theorem row9424 : Covered 9424 9425 :=
  one (certified_pair (j:=9424) (d:=39) p1421440763 p1421440841 (by decide +kernel))
private theorem p93229 : Nat.Prime 93229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p457 .nil)))) (by decide +kernel)
private theorem p1421742251 : Nat.Prime 1421742251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (61, 1), (93229, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p93229 .nil)))) (by decide +kernel)
private theorem p416201 : Nat.Prime 416201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (2081, 1)]) (.cons p2 (.cons p5 (.cons p2081 .nil))) (by decide +kernel)
private theorem p1421742617 : Nat.Prime 1421742617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (61, 1), (416201, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p416201 .nil)))) (by decide +kernel)
private theorem row9425 : Covered 9425 9426 :=
  one (certified_pair (j:=9425) (d:=183) p1421742251 p1421742617 (by decide +kernel))
private theorem p56809 : Nat.Prime 56809 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p1422042889 : Nat.Prime 1422042889 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (149, 1), (56809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p56809 .nil))))) (by decide +kernel)
private theorem p1795511 : Nat.Prime 1795511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (409, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p439 .nil)))) (by decide +kernel)
private theorem p3591023 : Nat.Prime 3591023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1795511, 1)]) (.cons p2 (.cons p1795511 .nil)) (by decide +kernel)
private theorem p7182047 : Nat.Prime 7182047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3591023, 1)]) (.cons p2 (.cons p3591023 .nil)) (by decide +kernel)
private theorem p1422045307 : Nat.Prime 1422045307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (7182047, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7182047 .nil)))) (by decide +kernel)
private theorem row9426 : Covered 9426 9427 :=
  one (certified_pair (j:=9426) (d:=1209) p1422042889 p1422045307 (by decide +kernel))
private theorem p23705761 : Nat.Prime 23705761 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (13, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p142234567 : Nat.Prime 142234567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23705761, 1)]) (.cons p2 (.cons p3 (.cons p23705761 .nil))) (by decide +kernel)
private theorem p1422345671 : Nat.Prime 1422345671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (142234567, 1)]) (.cons p2 (.cons p5 (.cons p142234567 .nil))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p73181 : Nat.Prime 73181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3659, 1)]) (.cons p2 (.cons p5 (.cons p3659 .nil))) (by decide +kernel)
private theorem p1422345917 : Nat.Prime 1422345917 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (113, 1), (73181, 1)]) (.cons p2 (.cons p43 (.cons p113 (.cons p73181 .nil)))) (by decide +kernel)
private theorem row9427 : Covered 9427 9428 :=
  one (certified_pair (j:=9427) (d:=123) p1422345671 p1422345917 (by decide +kernel))
private theorem p75161 : Nat.Prime 75161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1879, 1)]) (.cons p2 (.cons p5 (.cons p1879 .nil))) (by decide +kernel)
private theorem p177830927 : Nat.Prime 177830927 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 2), (75161, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p75161 .nil)))) (by decide +kernel)
private theorem p1422647417 : Nat.Prime 1422647417 :=
  certified_prime (a:=3) (f:=[(2, 3), (177830927, 1)]) (.cons p2 (.cons p177830927 .nil)) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p1422647627 : Nat.Prime 1422647627 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (2099, 1), (2999, 1)]) (.cons p2 (.cons p113 (.cons p2099 (.cons p2999 .nil)))) (by decide +kernel)
private theorem row9428 : Covered 9428 9429 :=
  one (certified_pair (j:=9428) (d:=105) p1422647417 p1422647627 (by decide +kernel))
private theorem p1693987 : Nat.Prime 1693987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p761 .nil))))) (by decide +kernel)
private theorem p1422949081 : Nat.Prime 1422949081 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1693987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1693987 .nil))))) (by decide +kernel)
private theorem p58601 : Nat.Prime 58601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p1422949483 : Nat.Prime 1422949483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (71, 1), (58601, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p58601 .nil))))) (by decide +kernel)
private theorem row9429 : Covered 9429 9430 :=
  one (certified_pair (j:=9429) (d:=201) p1422949081 p1422949483 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p70879 : Nat.Prime 70879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11813, 1)]) (.cons p2 (.cons p3 (.cons p11813 .nil))) (by decide +kernel)
private theorem p1423250321 : Nat.Prime 1423250321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (251, 1), (70879, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p70879 .nil)))) (by decide +kernel)
private theorem p2835163 : Nat.Prime 2835163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1423251827 : Nat.Prime 1423251827 :=
  certified_prime (a:=2) (f:=[(2, 1), (251, 1), (2835163, 1)]) (.cons p2 (.cons p251 (.cons p2835163 .nil))) (by decide +kernel)
private theorem row9430 : Covered 9430 9431 :=
  one (certified_pair (j:=9430) (d:=753) p1423250321 p1423251827 (by decide +kernel))
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p119747 : Nat.Prime 119747 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (5443, 1)]) (.cons p2 (.cons p11 (.cons p5443 .nil))) (by decide +kernel)
private theorem p1423552337 : Nat.Prime 1423552337 :=
  certified_prime (a:=3) (f:=[(2, 4), (743, 1), (119747, 1)]) (.cons p2 (.cons p743 (.cons p119747 .nil))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p103171 : Nat.Prime 103171 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p181 .nil))))) (by decide +kernel)
private theorem p1423553459 : Nat.Prime 1423553459 :=
  certified_prime (a:=2) (f:=[(2, 1), (6899, 1), (103171, 1)]) (.cons p2 (.cons p6899 (.cons p103171 .nil))) (by decide +kernel)
private theorem row9431 : Covered 9431 9432 :=
  one (certified_pair (j:=9431) (d:=561) p1423552337 p1423553459 (by decide +kernel))
private theorem p50707 : Nat.Prime 50707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p912727 : Nat.Prime 912727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (50707, 1)]) (.cons p2 (.cons p3 (.cons p50707 .nil))) (by decide +kernel)
private theorem p1423854121 : Nat.Prime 1423854121 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (912727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p912727 .nil))))) (by decide +kernel)
private theorem p2137921 : Nat.Prime 2137921 :=
  certified_prime (a:=29) (f:=[(2, 6), (3, 1), (5, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p131 .nil))))) (by decide +kernel)
private theorem p1423855387 : Nat.Prime 1423855387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (2137921, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2137921 .nil)))) (by decide +kernel)
private theorem row9432 : Covered 9432 9433 :=
  one (certified_pair (j:=9432) (d:=633) p1423854121 p1423855387 (by decide +kernel))
private theorem p142415617 : Nat.Prime 142415617 :=
  certified_prime (a:=55) (f:=[(2, 8), (3, 1), (7, 1), (59, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p449 .nil))))) (by decide +kernel)
private theorem p1424156171 : Nat.Prime 1424156171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (142415617, 1)]) (.cons p2 (.cons p5 (.cons p142415617 .nil))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p820367 : Nat.Prime 820367 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (2371, 1)]) (.cons p2 (.cons p173 (.cons p2371 .nil))) (by decide +kernel)
private theorem p1424157113 : Nat.Prime 1424157113 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 1), (820367, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p820367 .nil)))) (by decide +kernel)
private theorem row9433 : Covered 9433 9434 :=
  one (certified_pair (j:=9433) (d:=471) p1424156171 p1424157113 (by decide +kernel))
private theorem p321403 : Nat.Prime 321403 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p137 .nil))))) (by decide +kernel)
private theorem p1424458097 : Nat.Prime 1424458097 :=
  certified_prime (a:=3) (f:=[(2, 4), (277, 1), (321403, 1)]) (.cons p2 (.cons p277 (.cons p321403 .nil))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p1794029 : Nat.Prime 1794029 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (6317, 1)]) (.cons p2 (.cons p71 (.cons p6317 .nil))) (by decide +kernel)
private theorem p1424459027 : Nat.Prime 1424459027 :=
  certified_prime (a:=2) (f:=[(2, 1), (397, 1), (1794029, 1)]) (.cons p2 (.cons p397 (.cons p1794029 .nil))) (by decide +kernel)
private theorem row9434 : Covered 9434 9435 :=
  one (certified_pair (j:=9434) (d:=465) p1424458097 p1424459027 (by decide +kernel))
private theorem p37313 : Nat.Prime 37313 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p2761163 : Nat.Prime 2761163 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (37313, 1)]) (.cons p2 (.cons p37 (.cons p37313 .nil))) (by decide +kernel)
private theorem p5522327 : Nat.Prime 5522327 :=
  certified_prime (a:=5) (f:=[(2, 1), (2761163, 1)]) (.cons p2 (.cons p2761163 .nil)) (by decide +kernel)
private theorem p1424760367 : Nat.Prime 1424760367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (5522327, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p5522327 .nil)))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p193057 : Nat.Prime 193057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p2011 .nil))) (by decide +kernel)
private theorem p1424760661 : Nat.Prime 1424760661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (41, 1), (193057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p193057 .nil))))) (by decide +kernel)
private theorem row9435 : Covered 9435 9436 :=
  one (certified_pair (j:=9435) (d:=147) p1424760367 p1424760661 (by decide +kernel))
private theorem p15569 : Nat.Prime 15569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p139 .nil))) (by decide +kernel)
private theorem p1425061709 : Nat.Prime 1425061709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (467, 1), (15569, 1)]) (.cons p2 (.cons p7 (.cons p467 (.cons p15569 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p201337 : Nat.Prime 201337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (8389, 1)]) (.cons p2 (.cons p3 (.cons p8389 .nil))) (by decide +kernel)
private theorem p1425063287 : Nat.Prime 1425063287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3539, 1), (201337, 1)]) (.cons p2 (.cons p3539 (.cons p201337 .nil))) (by decide +kernel)
private theorem row9436 : Covered 9436 9437 :=
  one (certified_pair (j:=9436) (d:=789) p1425061709 p1425063287 (by decide +kernel))
private theorem p15641 : Nat.Prime 15641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1425364331 : Nat.Prime 1425364331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (701, 1), (15641, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p701 (.cons p15641 .nil))))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p1272647 : Nat.Prime 1272647 :=
  certified_prime (a:=5) (f:=[(2, 1), (233, 1), (2731, 1)]) (.cons p2 (.cons p233 (.cons p2731 .nil))) (by decide +kernel)
private theorem p25452941 : Nat.Prime 25452941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1272647, 1)]) (.cons p2 (.cons p5 (.cons p1272647 .nil))) (by decide +kernel)
private theorem p1425364697 : Nat.Prime 1425364697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (25452941, 1)]) (.cons p2 (.cons p7 (.cons p25452941 .nil))) (by decide +kernel)
private theorem row9437 : Covered 9437 9438 :=
  one (certified_pair (j:=9437) (d:=183) p1425364331 p1425364697 (by decide +kernel))
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1425666397 : Nat.Prime 1425666397 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (349, 1), (4421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p349 (.cons p4421 .nil)))))) (by decide +kernel)
private theorem p7200337 : Nat.Prime 7200337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (11, 1), (13, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p1425666727 : Nat.Prime 1425666727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (7200337, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7200337 .nil)))) (by decide +kernel)
private theorem row9438 : Covered 9438 9439 :=
  one (certified_pair (j:=9438) (d:=165) p1425666397 p1425666727 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p8590171 : Nat.Prime 8590171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 (.cons p1019 .nil))))) (by decide +kernel)
private theorem p1425968387 : Nat.Prime 1425968387 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (8590171, 1)]) (.cons p2 (.cons p83 (.cons p8590171 .nil))) (by decide +kernel)
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p506381 : Nat.Prime 506381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3617, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3617 .nil)))) (by decide +kernel)
private theorem p1425968897 : Nat.Prime 1425968897 :=
  certified_prime (a:=3) (f:=[(2, 8), (11, 1), (506381, 1)]) (.cons p2 (.cons p11 (.cons p506381 .nil))) (by decide +kernel)
private theorem row9439 : Covered 9439 9440 :=
  one (certified_pair (j:=9439) (d:=255) p1425968387 p1425968897 (by decide +kernel))
private theorem p16979 : Nat.Prime 16979 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (653, 1)]) (.cons p2 (.cons p13 (.cons p653 .nil))) (by decide +kernel)
private theorem p1426269959 : Nat.Prime 1426269959 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (433, 1), (16979, 1)]) (.cons p2 (.cons p97 (.cons p433 (.cons p16979 .nil)))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p27428299 : Nat.Prime 27428299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (977, 1), (4679, 1)]) (.cons p2 (.cons p3 (.cons p977 (.cons p4679 .nil)))) (by decide +kernel)
private theorem p1426271549 : Nat.Prime 1426271549 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (27428299, 1)]) (.cons p2 (.cons p13 (.cons p27428299 .nil))) (by decide +kernel)
private theorem row9440 : Covered 9440 9441 :=
  one (certified_pair (j:=9440) (d:=795) p1426269959 p1426271549 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p120937 : Nat.Prime 120937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5039, 1)]) (.cons p2 (.cons p3 (.cons p5039 .nil))) (by decide +kernel)
private theorem p1426572853 : Nat.Prime 1426572853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (983, 1), (120937, 1)]) (.cons p2 (.cons p3 (.cons p983 (.cons p120937 .nil)))) (by decide +kernel)
private theorem p187067 : Nat.Prime 187067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (773, 1)]) (.cons p2 (.cons p11 (.cons p773 .nil))) (by decide +kernel)
private theorem p1426572943 : Nat.Prime 1426572943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (41, 1), (187067, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p187067 .nil))))) (by decide +kernel)
private theorem row9441 : Covered 9441 9442 :=
  one (certified_pair (j:=9441) (d:=45) p1426572853 p1426572943 (by decide +kernel))
private theorem p95789 : Nat.Prime 95789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p311 .nil)))) (by decide +kernel)
private theorem p766313 : Nat.Prime 766313 :=
  certified_prime (a:=3) (f:=[(2, 3), (95789, 1)]) (.cons p2 (.cons p95789 .nil)) (by decide +kernel)
private theorem p1426874807 : Nat.Prime 1426874807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (19, 1), (766313, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p766313 .nil)))) (by decide +kernel)
private theorem p16673 : Nat.Prime 16673 :=
  certified_prime (a:=3) (f:=[(2, 5), (521, 1)]) (.cons p2 (.cons p521 .nil)) (by decide +kernel)
private theorem p1426875341 : Nat.Prime 1426875341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (389, 1), (16673, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p389 (.cons p16673 .nil))))) (by decide +kernel)
private theorem row9442 : Covered 9442 9443 :=
  one (certified_pair (j:=9442) (d:=267) p1426874807 p1426875341 (by decide +kernel))
private theorem p1427176661 : Nat.Prime 1427176661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (433, 1), (1811, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p433 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p59219 : Nat.Prime 59219 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1021, 1)]) (.cons p2 (.cons p29 (.cons p1021 .nil))) (by decide +kernel)
private theorem p713588951 : Nat.Prime 713588951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (241, 1), (59219, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p59219 .nil)))) (by decide +kernel)
private theorem p1427177903 : Nat.Prime 1427177903 :=
  certified_prime (a:=5) (f:=[(2, 1), (713588951, 1)]) (.cons p2 (.cons p713588951 .nil)) (by decide +kernel)
private theorem row9443 : Covered 9443 9444 :=
  one (certified_pair (j:=9443) (d:=621) p1427176661 p1427177903 (by decide +kernel))
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1427479033 : Nat.Prime 1427479033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (1733, 1), (4903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1733 (.cons p4903 .nil))))) (by decide +kernel)
private theorem p1427480011 : Nat.Prime 1427480011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (11, 1), (151, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p151 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem row9444 : Covered 9444 9445 :=
  one (certified_pair (j:=9444) (d:=489) p1427479033 p1427480011 (by decide +kernel))
private theorem p21569 : Nat.Prime 21569 :=
  certified_prime (a:=3) (f:=[(2, 6), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p713890763 : Nat.Prime 713890763 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (67, 1), (21569, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p67 (.cons p21569 .nil))))) (by decide +kernel)
private theorem p1427781527 : Nat.Prime 1427781527 :=
  certified_prime (a:=5) (f:=[(2, 1), (713890763, 1)]) (.cons p2 (.cons p713890763 .nil)) (by decide +kernel)
private theorem p1427782061 : Nat.Prime 1427782061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (67, 1), (233, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 (.cons p233 (.cons p269 .nil)))))) (by decide +kernel)
private theorem row9445 : Covered 9445 9446 :=
  one (certified_pair (j:=9445) (d:=267) p1427781527 p1427782061 (by decide +kernel))
private theorem p407791 : Nat.Prime 407791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p197 .nil))))) (by decide +kernel)
private theorem p1428084083 : Nat.Prime 1428084083 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (103, 1), (407791, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p407791 .nil)))) (by decide +kernel)
private theorem p980827 : Nat.Prime 980827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p193 .nil))))) (by decide +kernel)
private theorem p1428084113 : Nat.Prime 1428084113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (980827, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p980827 .nil)))) (by decide +kernel)
private theorem row9446 : Covered 9446 9447 :=
  one (certified_pair (j:=9446) (d:=15) p1428084083 p1428084113 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1428386149 : Nat.Prime 1428386149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (1097, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1097 (.cons p5167 .nil))))) (by decide +kernel)
private theorem p109859 : Nat.Prime 109859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (19, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1428386719 : Nat.Prime 1428386719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (197, 1), (109859, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 (.cons p109859 .nil))))) (by decide +kernel)
private theorem row9447 : Covered 9447 9448 :=
  one (certified_pair (j:=9447) (d:=285) p1428386149 p1428386719 (by decide +kernel))
private theorem p227281 : Nat.Prime 227281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p947 .nil)))) (by decide +kernel)
private theorem p1428688367 : Nat.Prime 1428688367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (449, 1), (227281, 1)]) (.cons p2 (.cons p7 (.cons p449 (.cons p227281 .nil)))) (by decide +kernel)
private theorem p101383 : Nat.Prime 101383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p277 .nil)))) (by decide +kernel)
private theorem p1428689237 : Nat.Prime 1428689237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (271, 1), (101383, 1)]) (.cons p2 (.cons p13 (.cons p271 (.cons p101383 .nil)))) (by decide +kernel)
private theorem row9448 : Covered 9448 9449 :=
  one (certified_pair (j:=9448) (d:=435) p1428688367 p1428689237 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p31699 : Nat.Prime 31699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p15532511 : Nat.Prime 15532511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (31699, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31699 .nil)))) (by decide +kernel)
private theorem p1428991013 : Nat.Prime 1428991013 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (15532511, 1)]) (.cons p2 (.cons p23 (.cons p15532511 .nil))) (by decide +kernel)
private theorem p1473187 : Nat.Prime 1473187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p1428991391 : Nat.Prime 1428991391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (97, 1), (1473187, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p1473187 .nil)))) (by decide +kernel)
private theorem row9449 : Covered 9449 9450 :=
  one (certified_pair (j:=9449) (d:=189) p1428991013 p1428991391 (by decide +kernel))
private theorem p102679 : Nat.Prime 102679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1026791 : Nat.Prime 1026791 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (102679, 1)]) (.cons p2 (.cons p5 (.cons p102679 .nil))) (by decide +kernel)
private theorem p8214329 : Nat.Prime 8214329 :=
  certified_prime (a:=3) (f:=[(2, 3), (1026791, 1)]) (.cons p2 (.cons p1026791 .nil)) (by decide +kernel)
private theorem p1429293247 : Nat.Prime 1429293247 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29, 1), (8214329, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p8214329 .nil)))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p30937 : Nat.Prime 30937 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p309371 : Nat.Prime 309371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (30937, 1)]) (.cons p2 (.cons p5 (.cons p30937 .nil))) (by decide +kernel)
private theorem p1429294021 : Nat.Prime 1429294021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (309371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p309371 .nil)))))) (by decide +kernel)
private theorem row9450 : Covered 9450 9451 :=
  one (certified_pair (j:=9450) (d:=387) p1429293247 p1429294021 (by decide +kernel))
private theorem p247249 : Nat.Prime 247249 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1429593719 : Nat.Prime 1429593719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1), (247249, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p247249 .nil)))) (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p1429598477 : Nat.Prime 1429598477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3719, 1), (5653, 1)]) (.cons p2 (.cons p17 (.cons p3719 (.cons p5653 .nil)))) (by decide +kernel)
private theorem row9451 : Covered 9451 9452 :=
  one (certified_pair (j:=9451) (d:=2379) p1429593719 p1429598477 (by decide +kernel))
private theorem p30977 : Nat.Prime 30977 :=
  certified_prime (a:=3) (f:=[(2, 8), (11, 2)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1429898321 : Nat.Prime 1429898321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (577, 1), (30977, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p30977 .nil)))) (by decide +kernel)
private theorem p1429898867 : Nat.Prime 1429898867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (17, 1), (43, 1), (59, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p43 (.cons p59 (.cons p137 .nil)))))) (by decide +kernel)
private theorem row9452 : Covered 9452 9453 :=
  one (certified_pair (j:=9452) (d:=273) p1429898321 p1429898867 (by decide +kernel))
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p1430200687 : Nat.Prime 1430200687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (2281, 1), (3371, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2281 (.cons p3371 .nil))))) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18367 : Nat.Prime 18367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p3061 .nil))) (by decide +kernel)
private theorem p1430201557 : Nat.Prime 1430201557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (103, 1), (18367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p18367 .nil))))) (by decide +kernel)
private theorem row9453 : Covered 9453 9454 :=
  one (certified_pair (j:=9453) (d:=435) p1430200687 p1430201557 (by decide +kernel))
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p104173 : Nat.Prime 104173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8681, 1)]) (.cons p2 (.cons p3 (.cons p8681 .nil))) (by decide +kernel)
private theorem p1430503637 : Nat.Prime 1430503637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3433, 1), (104173, 1)]) (.cons p2 (.cons p3433 (.cons p104173 .nil))) (by decide +kernel)
private theorem p6151 : Nat.Prime 6151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p61511 : Nat.Prime 61511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6151, 1)]) (.cons p2 (.cons p5 (.cons p6151 .nil))) (by decide +kernel)
private theorem p369067 : Nat.Prime 369067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61511, 1)]) (.cons p2 (.cons p3 (.cons p61511 .nil))) (by decide +kernel)
private theorem p42073639 : Nat.Prime 42073639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (369067, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p369067 .nil)))) (by decide +kernel)
private theorem p1430503727 : Nat.Prime 1430503727 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (42073639, 1)]) (.cons p2 (.cons p17 (.cons p42073639 .nil))) (by decide +kernel)
private theorem row9454 : Covered 9454 9455 :=
  one (certified_pair (j:=9454) (d:=45) p1430503637 p1430503727 (by decide +kernel))
private theorem p9109 : Nat.Prime 9109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1949327 : Nat.Prime 1949327 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (9109, 1)]) (.cons p2 (.cons p107 (.cons p9109 .nil))) (by decide +kernel)
private theorem p1430806019 : Nat.Prime 1430806019 :=
  certified_prime (a:=2) (f:=[(2, 1), (367, 1), (1949327, 1)]) (.cons p2 (.cons p367 (.cons p1949327 .nil))) (by decide +kernel)
private theorem p174659 : Nat.Prime 174659 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (467, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p467 .nil)))) (by decide +kernel)
private theorem p1430806529 : Nat.Prime 1430806529 :=
  certified_prime (a:=3) (f:=[(2, 13), (174659, 1)]) (.cons p2 (.cons p174659 .nil)) (by decide +kernel)
private theorem row9455 : Covered 9455 9456 :=
  one (certified_pair (j:=9455) (d:=255) p1430806019 p1430806529 (by decide +kernel))
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p74143 : Nat.Prime 74143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (1373, 1)]) (.cons p2 (.cons p3 (.cons p1373 .nil))) (by decide +kernel)
private theorem p1431108187 : Nat.Prime 1431108187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3217, 1), (74143, 1)]) (.cons p2 (.cons p3 (.cons p3217 (.cons p74143 .nil)))) (by decide +kernel)
private theorem p23719 : Nat.Prime 23719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p67 .nil)))) (by decide +kernel)
private theorem p59629567 : Nat.Prime 59629567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (419, 1), (23719, 1)]) (.cons p2 (.cons p3 (.cons p419 (.cons p23719 .nil)))) (by decide +kernel)
private theorem p1431109609 : Nat.Prime 1431109609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (59629567, 1)]) (.cons p2 (.cons p3 (.cons p59629567 .nil))) (by decide +kernel)
private theorem row9456 : Covered 9456 9457 :=
  one (certified_pair (j:=9456) (d:=711) p1431108187 p1431109609 (by decide +kernel))
private theorem p1431411437 : Nat.Prime 1431411437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (139, 1), (1489, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p139 (.cons p1489 .nil)))))) (by decide +kernel)
private theorem p15443 : Nat.Prime 15443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1103, 1)]) (.cons p2 (.cons p7 (.cons p1103 .nil))) (by decide +kernel)
private theorem p1431411671 : Nat.Prime 1431411671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (31, 1), (15443, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p31 (.cons p15443 .nil)))))) (by decide +kernel)
private theorem row9457 : Covered 9457 9458 :=
  one (certified_pair (j:=9457) (d:=117) p1431411437 p1431411671 (by decide +kernel))
private theorem p4137901 : Nat.Prime 4137901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p1431713747 : Nat.Prime 1431713747 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (4137901, 1)]) (.cons p2 (.cons p173 (.cons p4137901 .nil))) (by decide +kernel)
private theorem p22769 : Nat.Prime 22769 :=
  certified_prime (a:=3) (f:=[(2, 4), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p89482171 : Nat.Prime 89482171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1), (22769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p22769 .nil))))) (by decide +kernel)
private theorem p1431714737 : Nat.Prime 1431714737 :=
  certified_prime (a:=3) (f:=[(2, 4), (89482171, 1)]) (.cons p2 (.cons p89482171 .nil)) (by decide +kernel)
private theorem row9458 : Covered 9458 9459 :=
  one (certified_pair (j:=9458) (d:=495) p1431713747 p1431714737 (by decide +kernel))
private theorem p20899 : Nat.Prime 20899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p83597 : Nat.Prime 83597 :=
  certified_prime (a:=2) (f:=[(2, 2), (20899, 1)]) (.cons p2 (.cons p20899 .nil)) (by decide +kernel)
private theorem p1432016611 : Nat.Prime 1432016611 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (571, 1), (83597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p571 (.cons p83597 .nil))))) (by decide +kernel)
private theorem p1356077 : Nat.Prime 1356077 :=
  certified_prime (a:=2) (f:=[(2, 2), (347, 1), (977, 1)]) (.cons p2 (.cons p347 (.cons p977 .nil))) (by decide +kernel)
private theorem p1432017313 : Nat.Prime 1432017313 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (1356077, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1356077 .nil)))) (by decide +kernel)
private theorem row9459 : Covered 9459 9460 :=
  one (certified_pair (j:=9459) (d:=351) p1432016611 p1432017313 (by decide +kernel))
private theorem p468691 : Nat.Prime 468691 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p919 .nil))))) (by decide +kernel)
private theorem p716159849 : Nat.Prime 716159849 :=
  certified_prime (a:=3) (f:=[(2, 3), (191, 1), (468691, 1)]) (.cons p2 (.cons p191 (.cons p468691 .nil))) (by decide +kernel)
private theorem p1432319699 : Nat.Prime 1432319699 :=
  certified_prime (a:=2) (f:=[(2, 1), (716159849, 1)]) (.cons p2 (.cons p716159849 .nil)) (by decide +kernel)
private theorem p9601 : Nat.Prime 9601 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p345637 : Nat.Prime 345637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (9601, 1)]) (.cons p2 (.cons p3 (.cons p9601 .nil))) (by decide +kernel)
private theorem p1432319729 : Nat.Prime 1432319729 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (37, 1), (345637, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p345637 .nil)))) (by decide +kernel)
private theorem row9460 : Covered 9460 9461 :=
  one (certified_pair (j:=9460) (d:=15) p1432319699 p1432319729 (by decide +kernel))
private theorem p25169 : Nat.Prime 25169 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (13, 1)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p503381 : Nat.Prime 503381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (25169, 1)]) (.cons p2 (.cons p5 (.cons p25169 .nil))) (by decide +kernel)
private theorem p1432622327 : Nat.Prime 1432622327 :=
  certified_prime (a:=5) (f:=[(2, 1), (1423, 1), (503381, 1)]) (.cons p2 (.cons p1423 (.cons p503381 .nil))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p975901 : Nat.Prime 975901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (3253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3253 .nil)))) (by decide +kernel)
private theorem p1432622669 : Nat.Prime 1432622669 :=
  certified_prime (a:=2) (f:=[(2, 2), (367, 1), (975901, 1)]) (.cons p2 (.cons p367 (.cons p975901 .nil))) (by decide +kernel)
private theorem row9461 : Covered 9461 9462 :=
  one (certified_pair (j:=9461) (d:=171) p1432622327 p1432622669 (by decide +kernel))
private theorem p356449 : Nat.Prime 356449 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1432924981 : Nat.Prime 1432924981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (67, 1), (356449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p356449 .nil))))) (by decide +kernel)
private theorem p8839 : Nat.Prime 8839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p1432925647 : Nat.Prime 1432925647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (659, 1), (8839, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p659 (.cons p8839 .nil))))) (by decide +kernel)
private theorem row9462 : Covered 9462 9463 :=
  one (certified_pair (j:=9462) (d:=333) p1432924981 p1432925647 (by decide +kernel))
private theorem p1218731 : Nat.Prime 1218731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (67, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 (.cons p107 .nil))))) (by decide +kernel)
private theorem p7312387 : Nat.Prime 7312387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1218731, 1)]) (.cons p2 (.cons p3 (.cons p1218731 .nil))) (by decide +kernel)
private theorem p1433227853 : Nat.Prime 1433227853 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (7312387, 1)]) (.cons p2 (.cons p7 (.cons p7312387 .nil))) (by decide +kernel)
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p517411 : Nat.Prime 517411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (5749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5749 .nil)))) (by decide +kernel)
private theorem p1433228471 : Nat.Prime 1433228471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (277, 1), (517411, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p517411 .nil)))) (by decide +kernel)
private theorem row9463 : Covered 9463 9464 :=
  one (certified_pair (j:=9463) (d:=309) p1433227853 p1433228471 (by decide +kernel))
private theorem p383297 : Nat.Prime 383297 :=
  certified_prime (a:=5) (f:=[(2, 6), (53, 1), (113, 1)]) (.cons p2 (.cons p53 (.cons p113 .nil))) (by decide +kernel)
private theorem p1433530781 : Nat.Prime 1433530781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (383297, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p383297 .nil))))) (by decide +kernel)
private theorem p2178619 : Nat.Prime 2178619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p31 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p1433531303 : Nat.Prime 1433531303 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (47, 1), (2178619, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p2178619 .nil)))) (by decide +kernel)
private theorem row9464 : Covered 9464 9465 :=
  one (certified_pair (j:=9464) (d:=261) p1433530781 p1433531303 (by decide +kernel))
private theorem p10289 : Nat.Prime 10289 :=
  certified_prime (a:=3) (f:=[(2, 4), (643, 1)]) (.cons p2 (.cons p643 .nil)) (by decide +kernel)
private theorem p34138903 : Nat.Prime 34138903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (79, 1), (10289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p10289 .nil))))) (by decide +kernel)
private theorem p1433833927 : Nat.Prime 1433833927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (34138903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p34138903 .nil)))) (by decide +kernel)
private theorem p23897233 : Nat.Prime 23897233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (263, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p631 .nil)))) (by decide +kernel)
private theorem p1433833981 : Nat.Prime 1433833981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23897233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23897233 .nil)))) (by decide +kernel)
private theorem row9465 : Covered 9465 9466 :=
  one (certified_pair (j:=9465) (d:=27) p1433833927 p1433833981 (by decide +kernel))
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p89633527 : Nat.Prime 89633527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (83, 1), (9473, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 (.cons p9473 .nil))))) (by decide +kernel)
private theorem p1434136433 : Nat.Prime 1434136433 :=
  certified_prime (a:=3) (f:=[(2, 4), (89633527, 1)]) (.cons p2 (.cons p89633527 .nil)) (by decide +kernel)
private theorem p32707 : Nat.Prime 32707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1766179 : Nat.Prime 1766179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (32707, 1)]) (.cons p2 (.cons p3 (.cons p32707 .nil))) (by decide +kernel)
private theorem p102438383 : Nat.Prime 102438383 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1766179, 1)]) (.cons p2 (.cons p29 (.cons p1766179 .nil))) (by decide +kernel)
private theorem p1434137363 : Nat.Prime 1434137363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (102438383, 1)]) (.cons p2 (.cons p7 (.cons p102438383 .nil))) (by decide +kernel)
private theorem row9466 : Covered 9466 9467 :=
  one (certified_pair (j:=9466) (d:=465) p1434136433 p1434137363 (by decide +kernel))
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p37748411 : Nat.Prime 37748411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (12541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p12541 .nil))))) (by decide +kernel)
private theorem p1434439619 : Nat.Prime 1434439619 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (37748411, 1)]) (.cons p2 (.cons p19 (.cons p37748411 .nil))) (by decide +kernel)
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p1434440129 : Nat.Prime 1434440129 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (179, 1), (11383, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p11383 .nil)))) (by decide +kernel)
private theorem row9467 : Covered 9467 9468 :=
  one (certified_pair (j:=9467) (d:=255) p1434439619 p1434440129 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p1434742213 : Nat.Prime 1434742213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (1847, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1847 (.cons p3407 .nil))))) (by decide +kernel)
private theorem p34283 : Nat.Prime 34283 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (281, 1)]) (.cons p2 (.cons p61 (.cons p281 .nil))) (by decide +kernel)
private theorem p1434743551 : Nat.Prime 1434743551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 2), (31, 1), (34283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p34283 .nil))))) (by decide +kernel)
private theorem row9468 : Covered 9468 9469 :=
  one (certified_pair (j:=9468) (d:=669) p1434742213 p1434743551 (by decide +kernel))
private theorem p13553 : Nat.Prime 13553 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1435045853 : Nat.Prime 1435045853 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (257, 1), (13553, 1)]) (.cons p2 (.cons p103 (.cons p257 (.cons p13553 .nil)))) (by decide +kernel)
private theorem p1205921 : Nat.Prime 1205921 :=
  certified_prime (a:=7) (f:=[(2, 5), (5, 1), (7537, 1)]) (.cons p2 (.cons p5 (.cons p7537 .nil))) (by decide +kernel)
private theorem p1435045991 : Nat.Prime 1435045991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (1205921, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1205921 .nil))))) (by decide +kernel)
private theorem row9469 : Covered 9469 9470 :=
  one (certified_pair (j:=9469) (d:=69) p1435045853 p1435045991 (by decide +kernel))
private theorem p10711559 : Nat.Prime 10711559 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (13, 2), (43, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p43 (.cons p67 .nil))))) (by decide +kernel)
private theorem p1435348907 : Nat.Prime 1435348907 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (10711559, 1)]) (.cons p2 (.cons p67 (.cons p10711559 .nil))) (by decide +kernel)
private theorem p815539 : Nat.Prime 815539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (43, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p109 .nil))))) (by decide +kernel)
private theorem p3262157 : Nat.Prime 3262157 :=
  certified_prime (a:=2) (f:=[(2, 2), (815539, 1)]) (.cons p2 (.cons p815539 .nil)) (by decide +kernel)
private theorem p1435349081 : Nat.Prime 1435349081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (3262157, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3262157 .nil)))) (by decide +kernel)
private theorem row9470 : Covered 9470 9471 :=
  one (certified_pair (j:=9470) (d:=87) p1435348907 p1435349081 (by decide +kernel))
private theorem p1627723 : Nat.Prime 1627723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (43, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p701 .nil)))) (by decide +kernel)
private theorem p1435651687 : Nat.Prime 1435651687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (1627723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1627723 .nil)))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p136417 : Nat.Prime 136417 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1435652509 : Nat.Prime 1435652509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (877, 1), (136417, 1)]) (.cons p2 (.cons p3 (.cons p877 (.cons p136417 .nil)))) (by decide +kernel)
private theorem row9471 : Covered 9471 9472 :=
  one (certified_pair (j:=9471) (d:=411) p1435651687 p1435652509 (by decide +kernel))
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p60923 : Nat.Prime 60923 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (367, 1)]) (.cons p2 (.cons p83 (.cons p367 .nil))) (by decide +kernel)
private theorem p1435955111 : Nat.Prime 1435955111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2357, 1), (60923, 1)]) (.cons p2 (.cons p5 (.cons p2357 (.cons p60923 .nil)))) (by decide +kernel)
private theorem p121321 : Nat.Prime 121321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1435955357 : Nat.Prime 1435955357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (269, 1), (121321, 1)]) (.cons p2 (.cons p11 (.cons p269 (.cons p121321 .nil)))) (by decide +kernel)
private theorem row9472 : Covered 9472 9473 :=
  one (certified_pair (j:=9472) (d:=123) p1435955111 p1435955357 (by decide +kernel))
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p1436258081 : Nat.Prime 1436258081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (947, 1), (9479, 1)]) (.cons p2 (.cons p5 (.cons p947 (.cons p9479 .nil)))) (by decide +kernel)
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p1067057 : Nat.Prime 1067057 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (3923, 1)]) (.cons p2 (.cons p17 (.cons p3923 .nil))) (by decide +kernel)
private theorem p1436258723 : Nat.Prime 1436258723 :=
  certified_prime (a:=2) (f:=[(2, 1), (673, 1), (1067057, 1)]) (.cons p2 (.cons p673 (.cons p1067057 .nil))) (by decide +kernel)
private theorem row9473 : Covered 9473 9474 :=
  one (certified_pair (j:=9473) (d:=321) p1436258081 p1436258723 (by decide +kernel))
private theorem p328883 : Nat.Prime 328883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (569, 1)]) (.cons p2 (.cons p17 (.cons p569 .nil))) (by decide +kernel)
private theorem p4604363 : Nat.Prime 4604363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (328883, 1)]) (.cons p2 (.cons p7 (.cons p328883 .nil))) (by decide +kernel)
private theorem p1436561257 : Nat.Prime 1436561257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (4604363, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4604363 .nil)))) (by decide +kernel)
private theorem p4433833 : Nat.Prime 4433833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p26602999 : Nat.Prime 26602999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4433833, 1)]) (.cons p2 (.cons p3 (.cons p4433833 .nil))) (by decide +kernel)
private theorem p1436561947 : Nat.Prime 1436561947 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (26602999, 1)]) (.cons p2 (.cons p3 (.cons p26602999 .nil))) (by decide +kernel)
private theorem row9474 : Covered 9474 9475 :=
  one (certified_pair (j:=9474) (d:=345) p1436561257 p1436561947 (by decide +kernel))
private theorem p62603 : Nat.Prime 62603 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (277, 1)]) (.cons p2 (.cons p113 (.cons p277 .nil))) (by decide +kernel)
private theorem p1436864057 : Nat.Prime 1436864057 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (151, 1), (62603, 1)]) (.cons p2 (.cons p19 (.cons p151 (.cons p62603 .nil)))) (by decide +kernel)
private theorem p20731 : Nat.Prime 20731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p1436865611 : Nat.Prime 1436865611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (239, 1), (20731, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p239 (.cons p20731 .nil))))) (by decide +kernel)
private theorem row9475 : Covered 9475 9476 :=
  one (certified_pair (j:=9475) (d:=777) p1436864057 p1436865611 (by decide +kernel))
private theorem p66733 : Nat.Prime 66733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p83 .nil)))) (by decide +kernel)
private theorem p266933 : Nat.Prime 266933 :=
  certified_prime (a:=2) (f:=[(2, 2), (66733, 1)]) (.cons p2 (.cons p66733 .nil)) (by decide +kernel)
private theorem p1437167273 : Nat.Prime 1437167273 :=
  certified_prime (a:=3) (f:=[(2, 3), (673, 1), (266933, 1)]) (.cons p2 (.cons p673 (.cons p266933 .nil))) (by decide +kernel)
private theorem p46853 : Nat.Prime 46853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1437168923 : Nat.Prime 1437168923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (313, 1), (46853, 1)]) (.cons p2 (.cons p7 (.cons p313 (.cons p46853 .nil)))) (by decide +kernel)
private theorem row9476 : Covered 9476 9477 :=
  one (certified_pair (j:=9476) (d:=825) p1437167273 p1437168923 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p17047 : Nat.Prime 17047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p1437471229 : Nat.Prime 1437471229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7027, 1), (17047, 1)]) (.cons p2 (.cons p3 (.cons p7027 (.cons p17047 .nil)))) (by decide +kernel)
private theorem p574529 : Nat.Prime 574529 :=
  certified_prime (a:=3) (f:=[(2, 6), (47, 1), (191, 1)]) (.cons p2 (.cons p47 (.cons p191 .nil))) (by decide +kernel)
private theorem p1437471559 : Nat.Prime 1437471559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1), (574529, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p574529 .nil)))) (by decide +kernel)
private theorem row9477 : Covered 9477 9478 :=
  one (certified_pair (j:=9477) (d:=165) p1437471229 p1437471559 (by decide +kernel))
private theorem p99431 : Nat.Prime 99431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (61, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p163 .nil)))) (by decide +kernel)
private theorem p596587 : Nat.Prime 596587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (99431, 1)]) (.cons p2 (.cons p3 (.cons p99431 .nil))) (by decide +kernel)
private theorem p1437774671 : Nat.Prime 1437774671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (241, 1), (596587, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p596587 .nil)))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p58153 : Nat.Prime 58153 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p2423 .nil))) (by decide +kernel)
private theorem p1437774773 : Nat.Prime 1437774773 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (883, 1), (58153, 1)]) (.cons p2 (.cons p7 (.cons p883 (.cons p58153 .nil)))) (by decide +kernel)
private theorem row9478 : Covered 9478 9479 :=
  one (certified_pair (j:=9478) (d:=51) p1437774671 p1437774773 (by decide +kernel))
private theorem p1438077083 : Nat.Prime 1438077083 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (199, 1), (499, 1), (557, 1)]) (.cons p2 (.cons p13 (.cons p199 (.cons p499 (.cons p557 .nil))))) (by decide +kernel)
private theorem p35951977 : Nat.Prime 35951977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (347, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p1438079081 : Nat.Prime 1438079081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (35951977, 1)]) (.cons p2 (.cons p5 (.cons p35951977 .nil))) (by decide +kernel)
private theorem row9479 : Covered 9479 9480 :=
  one (certified_pair (j:=9479) (d:=999) p1438077083 p1438079081 (by decide +kernel))
private theorem p47717 : Nat.Prime 47717 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (151, 1)]) (.cons p2 (.cons p79 (.cons p151 .nil))) (by decide +kernel)
private theorem p1438381249 : Nat.Prime 1438381249 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (157, 1), (47717, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p47717 .nil)))) (by decide +kernel)
private theorem p11821 : Nat.Prime 11821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p614693 : Nat.Prime 614693 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (11821, 1)]) (.cons p2 (.cons p13 (.cons p11821 .nil))) (by decide +kernel)
private theorem p18440791 : Nat.Prime 18440791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (614693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p614693 .nil)))) (by decide +kernel)
private theorem p1438381699 : Nat.Prime 1438381699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (18440791, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p18440791 .nil)))) (by decide +kernel)
private theorem row9480 : Covered 9480 9481 :=
  one (certified_pair (j:=9480) (d:=225) p1438381249 p1438381699 (by decide +kernel))
private theorem p26261 : Nat.Prime 26261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p840353 : Nat.Prime 840353 :=
  certified_prime (a:=3) (f:=[(2, 5), (26261, 1)]) (.cons p2 (.cons p26261 .nil)) (by decide +kernel)
private theorem p1438684337 : Nat.Prime 1438684337 :=
  certified_prime (a:=3) (f:=[(2, 4), (107, 1), (840353, 1)]) (.cons p2 (.cons p107 (.cons p840353 .nil))) (by decide +kernel)
private theorem p546613 : Nat.Prime 546613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p101 .nil))))) (by decide +kernel)
private theorem p51381623 : Nat.Prime 51381623 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (546613, 1)]) (.cons p2 (.cons p47 (.cons p546613 .nil))) (by decide +kernel)
private theorem p102763247 : Nat.Prime 102763247 :=
  certified_prime (a:=5) (f:=[(2, 1), (51381623, 1)]) (.cons p2 (.cons p51381623 .nil)) (by decide +kernel)
private theorem p1438685459 : Nat.Prime 1438685459 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (102763247, 1)]) (.cons p2 (.cons p7 (.cons p102763247 .nil))) (by decide +kernel)
private theorem row9481 : Covered 9481 9482 :=
  one (certified_pair (j:=9481) (d:=561) p1438684337 p1438685459 (by decide +kernel))
private theorem p1438988321 : Nat.Prime 1438988321 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (11, 1), (271, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p271 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p40177 : Nat.Prime 40177 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p160709 : Nat.Prime 160709 :=
  certified_prime (a:=2) (f:=[(2, 2), (40177, 1)]) (.cons p2 (.cons p40177 .nil)) (by decide +kernel)
private theorem p1438988387 : Nat.Prime 1438988387 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (37, 1), (160709, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p160709 .nil)))) (by decide +kernel)
private theorem row9482 : Covered 9482 9483 :=
  one (certified_pair (j:=9482) (d:=33) p1438988321 p1438988387 (by decide +kernel))
private theorem p4997539 : Nat.Prime 4997539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem p1439291233 : Nat.Prime 1439291233 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (4997539, 1)]) (.cons p2 (.cons p3 (.cons p4997539 .nil))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p30853 : Nat.Prime 30853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p1439292451 : Nat.Prime 1439292451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (311, 1), (30853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p30853 .nil))))) (by decide +kernel)
private theorem row9483 : Covered 9483 9484 :=
  one (certified_pair (j:=9483) (d:=609) p1439291233 p1439292451 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1439595233 : Nat.Prime 1439595233 :=
  certified_prime (a:=3) (f:=[(2, 5), (67, 1), (223, 1), (3011, 1)]) (.cons p2 (.cons p67 (.cons p223 (.cons p3011 .nil)))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p16477 : Nat.Prime 16477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p1373 .nil))) (by decide +kernel)
private theorem p1439595491 : Nat.Prime 1439595491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8737, 1), (16477, 1)]) (.cons p2 (.cons p5 (.cons p8737 (.cons p16477 .nil)))) (by decide +kernel)
private theorem row9484 : Covered 9484 9485 :=
  one (certified_pair (j:=9484) (d:=129) p1439595233 p1439595491 (by decide +kernel))
private theorem p1417223 : Nat.Prime 1417223 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (73, 1), (571, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p571 .nil)))) (by decide +kernel)
private theorem p1439898569 : Nat.Prime 1439898569 :=
  certified_prime (a:=3) (f:=[(2, 3), (127, 1), (1417223, 1)]) (.cons p2 (.cons p127 (.cons p1417223 .nil))) (by decide +kernel)
private theorem p12973 : Nat.Prime 12973 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p51424973 : Nat.Prime 51424973 :=
  certified_prime (a:=2) (f:=[(2, 2), (991, 1), (12973, 1)]) (.cons p2 (.cons p991 (.cons p12973 .nil))) (by decide +kernel)
private theorem p102849947 : Nat.Prime 102849947 :=
  certified_prime (a:=2) (f:=[(2, 1), (51424973, 1)]) (.cons p2 (.cons p51424973 .nil)) (by decide +kernel)
private theorem p1439899259 : Nat.Prime 1439899259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (102849947, 1)]) (.cons p2 (.cons p7 (.cons p102849947 .nil))) (by decide +kernel)
private theorem row9485 : Covered 9485 9486 :=
  one (certified_pair (j:=9485) (d:=345) p1439898569 p1439899259 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p29251 : Nat.Prime 29251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1440202237 : Nat.Prime 1440202237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (373, 1), (29251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p373 (.cons p29251 .nil))))) (by decide +kernel)
private theorem p9767 : Nat.Prime 9767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (257, 1)]) (.cons p2 (.cons p19 (.cons p257 .nil))) (by decide +kernel)
private theorem p240033793 : Nat.Prime 240033793 :=
  certified_prime (a:=5) (f:=[(2, 13), (3, 1), (9767, 1)]) (.cons p2 (.cons p3 (.cons p9767 .nil))) (by decide +kernel)
private theorem p1440202759 : Nat.Prime 1440202759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (240033793, 1)]) (.cons p2 (.cons p3 (.cons p240033793 .nil))) (by decide +kernel)
private theorem row9486 : Covered 9486 9487 :=
  one (certified_pair (j:=9486) (d:=261) p1440202237 p1440202759 (by decide +kernel))
private theorem p44111 : Nat.Prime 44111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p401 .nil)))) (by decide +kernel)
private theorem p88223 : Nat.Prime 88223 :=
  certified_prime (a:=5) (f:=[(2, 1), (44111, 1)]) (.cons p2 (.cons p44111 .nil)) (by decide +kernel)
private theorem p2293799 : Nat.Prime 2293799 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (88223, 1)]) (.cons p2 (.cons p13 (.cons p88223 .nil))) (by decide +kernel)
private theorem p4587599 : Nat.Prime 4587599 :=
  certified_prime (a:=7) (f:=[(2, 1), (2293799, 1)]) (.cons p2 (.cons p2293799 .nil)) (by decide +kernel)
private theorem p1440506087 : Nat.Prime 1440506087 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (4587599, 1)]) (.cons p2 (.cons p157 (.cons p4587599 .nil))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p2323397 : Nat.Prime 2323397 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (1609, 1)]) (.cons p2 (.cons p19 (.cons p1609 .nil))) (by decide +kernel)
private theorem p1440506141 : Nat.Prime 1440506141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (31, 1), (2323397, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2323397 .nil)))) (by decide +kernel)
private theorem row9487 : Covered 9487 9488 :=
  one (certified_pair (j:=9487) (d:=27) p1440506087 p1440506141 (by decide +kernel))
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p315967 : Nat.Prime 315967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (7523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7523 .nil)))) (by decide +kernel)
private theorem p36020239 : Nat.Prime 36020239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (315967, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p315967 .nil)))) (by decide +kernel)
private theorem p1440809561 : Nat.Prime 1440809561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (36020239, 1)]) (.cons p2 (.cons p5 (.cons p36020239 .nil))) (by decide +kernel)
private theorem p720404981 : Nat.Prime 720404981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (109, 1), (277, 1), (1193, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p277 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p1440809963 : Nat.Prime 1440809963 :=
  certified_prime (a:=2) (f:=[(2, 1), (720404981, 1)]) (.cons p2 (.cons p720404981 .nil)) (by decide +kernel)
private theorem row9488 : Covered 9488 9489 :=
  one (certified_pair (j:=9488) (d:=201) p1440809561 p1440809963 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p59159 : Nat.Prime 59159 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (2689, 1)]) (.cons p2 (.cons p11 (.cons p2689 .nil))) (by decide +kernel)
private theorem p1441113241 : Nat.Prime 1441113241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (29, 1), (59159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p59159 .nil)))))) (by decide +kernel)
private theorem p29209 : Nat.Prime 29209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p1217 .nil))) (by decide +kernel)
private theorem p1441113643 : Nat.Prime 1441113643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2741, 1), (29209, 1)]) (.cons p2 (.cons p3 (.cons p2741 (.cons p29209 .nil)))) (by decide +kernel)
private theorem row9489 : Covered 9489 9490 :=
  one (certified_pair (j:=9489) (d:=201) p1441113241 p1441113643 (by decide +kernel))
private theorem p6301 : Nat.Prime 6301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p18966011 : Nat.Prime 18966011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (6301, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p6301 .nil))))) (by decide +kernel)
private theorem p720708419 : Nat.Prime 720708419 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (18966011, 1)]) (.cons p2 (.cons p19 (.cons p18966011 .nil))) (by decide +kernel)
private theorem p1441416839 : Nat.Prime 1441416839 :=
  certified_prime (a:=7) (f:=[(2, 1), (720708419, 1)]) (.cons p2 (.cons p720708419 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p3399569 : Nat.Prime 3399569 :=
  certified_prime (a:=3) (f:=[(2, 4), (179, 1), (1187, 1)]) (.cons p2 (.cons p179 (.cons p1187 .nil))) (by decide +kernel)
private theorem p6799139 : Nat.Prime 6799139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3399569, 1)]) (.cons p2 (.cons p3399569 .nil)) (by decide +kernel)
private theorem p1441417469 : Nat.Prime 1441417469 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (6799139, 1)]) (.cons p2 (.cons p53 (.cons p6799139 .nil))) (by decide +kernel)
private theorem row9490 : Covered 9490 9491 :=
  one (certified_pair (j:=9490) (d:=315) p1441416839 p1441417469 (by decide +kernel))
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p12872507 : Nat.Prime 12872507 :=
  certified_prime (a:=2) (f:=[(2, 1), (937, 1), (6869, 1)]) (.cons p2 (.cons p937 (.cons p6869 .nil))) (by decide +kernel)
private theorem p180215099 : Nat.Prime 180215099 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (12872507, 1)]) (.cons p2 (.cons p7 (.cons p12872507 .nil))) (by decide +kernel)
private theorem p1441720793 : Nat.Prime 1441720793 :=
  certified_prime (a:=3) (f:=[(2, 3), (180215099, 1)]) (.cons p2 (.cons p180215099 .nil)) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p68863 : Nat.Prime 68863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p499 .nil)))) (by decide +kernel)
private theorem p275453 : Nat.Prime 275453 :=
  certified_prime (a:=2) (f:=[(2, 2), (68863, 1)]) (.cons p2 (.cons p68863 .nil)) (by decide +kernel)
private theorem p1441721003 : Nat.Prime 1441721003 :=
  certified_prime (a:=2) (f:=[(2, 1), (2617, 1), (275453, 1)]) (.cons p2 (.cons p2617 (.cons p275453 .nil))) (by decide +kernel)
private theorem row9491 : Covered 9491 9492 :=
  one (certified_pair (j:=9491) (d:=105) p1441720793 p1441721003 (by decide +kernel))
private theorem p26704159 : Nat.Prime 26704159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (37, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p37 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p1442024587 : Nat.Prime 1442024587 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (26704159, 1)]) (.cons p2 (.cons p3 (.cons p26704159 .nil))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1442024761 : Nat.Prime 1442024761 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 2), (19, 1), (5227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p5227 .nil)))))) (by decide +kernel)
private theorem row9492 : Covered 9492 9493 :=
  one (certified_pair (j:=9492) (d:=87) p1442024587 p1442024761 (by decide +kernel))
private theorem p1142891 : Nat.Prime 1142891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p563 .nil))))) (by decide +kernel)
private theorem p1442328443 : Nat.Prime 1442328443 :=
  certified_prime (a:=2) (f:=[(2, 1), (631, 1), (1142891, 1)]) (.cons p2 (.cons p631 (.cons p1142891 .nil))) (by decide +kernel)
private theorem p36058213 : Nat.Prime 36058213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (47, 1), (101, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p101 (.cons p211 .nil))))) (by decide +kernel)
private theorem p1442328521 : Nat.Prime 1442328521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (36058213, 1)]) (.cons p2 (.cons p5 (.cons p36058213 .nil))) (by decide +kernel)
private theorem row9493 : Covered 9493 9494 :=
  one (certified_pair (j:=9493) (d:=39) p1442328443 p1442328521 (by decide +kernel))
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p8486069 : Nat.Prime 8486069 :=
  certified_prime (a:=2) (f:=[(2, 2), (1109, 1), (1913, 1)]) (.cons p2 (.cons p1109 (.cons p1913 .nil))) (by decide +kernel)
private theorem p1442631731 : Nat.Prime 1442631731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (8486069, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p8486069 .nil)))) (by decide +kernel)
private theorem p16141 : Nat.Prime 16141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p96847 : Nat.Prime 96847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16141, 1)]) (.cons p2 (.cons p3 (.cons p16141 .nil))) (by decide +kernel)
private theorem p1442632913 : Nat.Prime 1442632913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1), (96847, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p96847 .nil)))) (by decide +kernel)
private theorem row9494 : Covered 9494 9495 :=
  one (certified_pair (j:=9494) (d:=591) p1442631731 p1442632913 (by decide +kernel))
private theorem p246403 : Nat.Prime 246403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 6), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1442935969 : Nat.Prime 1442935969 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (61, 1), (246403, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p246403 .nil)))) (by decide +kernel)
private theorem p1442936419 : Nat.Prime 1442936419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (19, 1), (23, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p23 (.cons p1021 .nil))))))) (by decide +kernel)
private theorem row9495 : Covered 9495 9496 :=
  one (certified_pair (j:=9495) (d:=225) p1442935969 p1442936419 (by decide +kernel))
private theorem p1443239843 : Nat.Prime 1443239843 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (89, 1), (113, 1), (593, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p113 (.cons p593 .nil))))) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p1218953 : Nat.Prime 1218953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (21767, 1)]) (.cons p2 (.cons p7 (.cons p21767 .nil))) (by decide +kernel)
private theorem p1443240353 : Nat.Prime 1443240353 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (1218953, 1)]) (.cons p2 (.cons p37 (.cons p1218953 .nil))) (by decide +kernel)
private theorem row9496 : Covered 9496 9497 :=
  one (certified_pair (j:=9496) (d:=255) p1443239843 p1443240353 (by decide +kernel))
private theorem p103110239 : Nat.Prime 103110239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (89, 1), (7523, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p89 (.cons p7523 .nil))))) (by decide +kernel)
private theorem p1443543347 : Nat.Prime 1443543347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (103110239, 1)]) (.cons p2 (.cons p7 (.cons p103110239 .nil))) (by decide +kernel)
private theorem p121921 : Nat.Prime 121921 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p18044309 : Nat.Prime 18044309 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (121921, 1)]) (.cons p2 (.cons p37 (.cons p121921 .nil))) (by decide +kernel)
private theorem p1443544721 : Nat.Prime 1443544721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (18044309, 1)]) (.cons p2 (.cons p5 (.cons p18044309 .nil))) (by decide +kernel)
private theorem row9497 : Covered 9497 9498 :=
  one (certified_pair (j:=9497) (d:=687) p1443543347 p1443544721 (by decide +kernel))
private theorem p6016033 : Nat.Prime 6016033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (11, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1443847921 : Nat.Prime 1443847921 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (6016033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6016033 .nil)))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p15307 : Nat.Prime 15307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p2551 .nil))) (by decide +kernel)
private theorem p1443848083 : Nat.Prime 1443848083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (199, 1), (15307, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p199 (.cons p15307 .nil))))) (by decide +kernel)
private theorem row9498 : Covered 9498 9499 :=
  one (certified_pair (j:=9498) (d:=81) p1443847921 p1443848083 (by decide +kernel))
private theorem p3454909 : Nat.Prime 3454909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p2267 .nil)))) (by decide +kernel)
private theorem p1444151963 : Nat.Prime 1444151963 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (3454909, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p3454909 .nil)))) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2123753 : Nat.Prime 2123753 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (3739, 1)]) (.cons p2 (.cons p71 (.cons p3739 .nil))) (by decide +kernel)
private theorem p1444152041 : Nat.Prime 1444152041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (2123753, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2123753 .nil)))) (by decide +kernel)
private theorem row9499 : Covered 9499 9500 :=
  one (certified_pair (j:=9499) (d:=39) p1444151963 p1444152041 (by decide +kernel))
private theorem p8501 : Nat.Prime 8501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 3), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p1444455917 : Nat.Prime 1444455917 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (397, 1), (8501, 1)]) (.cons p2 (.cons p107 (.cons p397 (.cons p8501 .nil)))) (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1444456151 : Nat.Prime 1444456151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (3767, 1), (7669, 1)]) (.cons p2 (.cons p5 (.cons p3767 (.cons p7669 .nil)))) (by decide +kernel)
private theorem row9500 : Covered 9500 9501 :=
  one (certified_pair (j:=9500) (d:=117) p1444455917 p1444456151 (by decide +kernel))
private theorem p1444759999 : Nat.Prime 1444759999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (1033, 1), (21191, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1033 (.cons p21191 .nil))))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p10945153 : Nat.Prime 10945153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 3), (3167, 1)]) (.cons p2 (.cons p3 (.cons p3167 .nil))) (by decide +kernel)
private theorem p1444760197 : Nat.Prime 1444760197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (10945153, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10945153 .nil)))) (by decide +kernel)
private theorem row9501 : Covered 9501 9502 :=
  one (certified_pair (j:=9501) (d:=99) p1444759999 p1444760197 (by decide +kernel))
private theorem p1468561 : Nat.Prime 1468561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (29, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p211 .nil))))) (by decide +kernel)
private theorem p361266007 : Nat.Prime 361266007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (1468561, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1468561 .nil)))) (by decide +kernel)
private theorem p1445064029 : Nat.Prime 1445064029 :=
  certified_prime (a:=2) (f:=[(2, 2), (361266007, 1)]) (.cons p2 (.cons p361266007 .nil)) (by decide +kernel)
private theorem p25913 : Nat.Prime 25913 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (79, 1)]) (.cons p2 (.cons p41 (.cons p79 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p27883 : Nat.Prime 27883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1549, 1)]) (.cons p2 (.cons p3 (.cons p1549 .nil))) (by decide +kernel)
private theorem p1445064359 : Nat.Prime 1445064359 :=
  certified_prime (a:=7) (f:=[(2, 1), (25913, 1), (27883, 1)]) (.cons p2 (.cons p25913 (.cons p27883 .nil))) (by decide +kernel)
private theorem row9502 : Covered 9502 9503 :=
  one (certified_pair (j:=9502) (d:=165) p1445064029 p1445064359 (by decide +kernel))
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12460069 : Nat.Prime 12460069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (4273, 1)]) (.cons p2 (.cons p3 (.cons p4273 .nil))) (by decide +kernel)
private theorem p722684003 : Nat.Prime 722684003 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (12460069, 1)]) (.cons p2 (.cons p29 (.cons p12460069 .nil))) (by decide +kernel)
private theorem p1445368007 : Nat.Prime 1445368007 :=
  certified_prime (a:=5) (f:=[(2, 1), (722684003, 1)]) (.cons p2 (.cons p722684003 .nil)) (by decide +kernel)
private theorem p2088683 : Nat.Prime 2088683 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (149, 1), (163, 1)]) (.cons p2 (.cons p43 (.cons p149 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1445368637 : Nat.Prime 1445368637 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (2088683, 1)]) (.cons p2 (.cons p173 (.cons p2088683 .nil))) (by decide +kernel)
private theorem row9503 : Covered 9503 9504 :=
  one (certified_pair (j:=9503) (d:=315) p1445368007 p1445368637 (by decide +kernel))
private theorem p4818907 : Nat.Prime 4818907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (233, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p383 .nil)))) (by decide +kernel)
private theorem p1445672101 : Nat.Prime 1445672101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (4818907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4818907 .nil)))) (by decide +kernel)
private theorem p521527 : Nat.Prime 521527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (5113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5113 .nil)))) (by decide +kernel)
private theorem p80315159 : Nat.Prime 80315159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (521527, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p521527 .nil)))) (by decide +kernel)
private theorem p1445672863 : Nat.Prime 1445672863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (80315159, 1)]) (.cons p2 (.cons p3 (.cons p80315159 .nil))) (by decide +kernel)
private theorem row9504 : Covered 9504 9505 :=
  one (certified_pair (j:=9504) (d:=381) p1445672101 p1445672863 (by decide +kernel))
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1307393 : Nat.Prime 1307393 :=
  certified_prime (a:=3) (f:=[(2, 8), (5107, 1)]) (.cons p2 (.cons p5107 .nil)) (by decide +kernel)
private theorem p1445976659 : Nat.Prime 1445976659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (1307393, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p1307393 .nil)))) (by decide +kernel)
private theorem p6951811 : Nat.Prime 6951811 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (43, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p43 (.cons p317 .nil)))))) (by decide +kernel)
private theorem p1445976689 : Nat.Prime 1445976689 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (6951811, 1)]) (.cons p2 (.cons p13 (.cons p6951811 .nil))) (by decide +kernel)
private theorem row9505 : Covered 9505 9506 :=
  one (certified_pair (j:=9505) (d:=15) p1445976659 p1445976689 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1446280439 : Nat.Prime 1446280439 :=
  certified_prime (a:=7) (f:=[(2, 1), (89, 1), (1459, 1), (5569, 1)]) (.cons p2 (.cons p89 (.cons p1459 (.cons p5569 .nil)))) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p4635517 : Nat.Prime 4635517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (47, 1), (8219, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p8219 .nil)))) (by decide +kernel)
private theorem p27813103 : Nat.Prime 27813103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4635517, 1)]) (.cons p2 (.cons p3 (.cons p4635517 .nil))) (by decide +kernel)
private theorem p1446281357 : Nat.Prime 1446281357 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (27813103, 1)]) (.cons p2 (.cons p13 (.cons p27813103 .nil))) (by decide +kernel)
private theorem row9506 : Covered 9506 9507 :=
  one (certified_pair (j:=9506) (d:=459) p1446280439 p1446281357 (by decide +kernel))
private theorem p1446585031 : Nat.Prime 1446585031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (1187, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1187 (.cons p1231 .nil)))))) (by decide +kernel)
private theorem p5241251 : Nat.Prime 5241251 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (7, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p599 .nil)))) (by decide +kernel)
private theorem p1446585277 : Nat.Prime 1446585277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (5241251, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5241251 .nil)))) (by decide +kernel)
private theorem row9507 : Covered 9507 9508 :=
  one (certified_pair (j:=9507) (d:=123) p1446585031 p1446585277 (by decide +kernel))
private theorem p51674617 : Nat.Prime 51674617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 2), (97, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p151 .nil))))) (by decide +kernel)
private theorem p1446889277 : Nat.Prime 1446889277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (51674617, 1)]) (.cons p2 (.cons p7 (.cons p51674617 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5280619 : Nat.Prime 5280619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p2131 .nil))))) (by decide +kernel)
private theorem p1446889607 : Nat.Prime 1446889607 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (5280619, 1)]) (.cons p2 (.cons p137 (.cons p5280619 .nil))) (by decide +kernel)
private theorem row9508 : Covered 9508 9509 :=
  one (certified_pair (j:=9508) (d:=165) p1446889277 p1446889607 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p621113 : Nat.Prime 621113 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (4567, 1)]) (.cons p2 (.cons p17 (.cons p4567 .nil))) (by decide +kernel)
private theorem p1447193291 : Nat.Prime 1447193291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (233, 1), (621113, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p621113 .nil)))) (by decide +kernel)
private theorem p1370449 : Nat.Prime 1370449 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (31, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p307 .nil)))) (by decide +kernel)
private theorem p16445389 : Nat.Prime 16445389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1370449, 1)]) (.cons p2 (.cons p3 (.cons p1370449 .nil))) (by decide +kernel)
private theorem p1447194233 : Nat.Prime 1447194233 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (16445389, 1)]) (.cons p2 (.cons p11 (.cons p16445389 .nil))) (by decide +kernel)
private theorem row9509 : Covered 9509 9510 :=
  one (certified_pair (j:=9509) (d:=471) p1447193291 p1447194233 (by decide +kernel))
private theorem p10052069 : Nat.Prime 10052069 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (61, 1), (3169, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p3169 .nil)))) (by decide +kernel)
private theorem p1447497937 : Nat.Prime 1447497937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (10052069, 1)]) (.cons p2 (.cons p3 (.cons p10052069 .nil))) (by decide +kernel)
private theorem p6892849 : Nat.Prime 6892849 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (151, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p317 .nil)))) (by decide +kernel)
private theorem p1447498291 : Nat.Prime 1447498291 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (6892849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6892849 .nil))))) (by decide +kernel)
private theorem row9510 : Covered 9510 9511 :=
  one (certified_pair (j:=9510) (d:=177) p1447497937 p1447498291 (by decide +kernel))
private theorem p513041 : Nat.Prime 513041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1447801703 : Nat.Prime 1447801703 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (83, 1), (513041, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p513041 .nil)))) (by decide +kernel)
private theorem p20887 : Nat.Prime 20887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1447803293 : Nat.Prime 1447803293 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (31, 1), (43, 1), (20887, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p43 (.cons p20887 .nil))))) (by decide +kernel)
private theorem row9511 : Covered 9511 9512 :=
  one (certified_pair (j:=9511) (d:=795) p1447801703 p1447803293 (by decide +kernel))
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p1448106719 : Nat.Prime 1448106719 :=
  certified_prime (a:=11) (f:=[(2, 1), (89, 1), (449, 1), (18119, 1)]) (.cons p2 (.cons p89 (.cons p449 (.cons p18119 .nil)))) (by decide +kernel)
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p51718111 : Nat.Prime 51718111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (199, 1), (8663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p8663 .nil))))) (by decide +kernel)
private theorem p1448107109 : Nat.Prime 1448107109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (51718111, 1)]) (.cons p2 (.cons p7 (.cons p51718111 .nil))) (by decide +kernel)
private theorem row9512 : Covered 9512 9513 :=
  one (certified_pair (j:=9512) (d:=195) p1448106719 p1448107109 (by decide +kernel))
private theorem p336683 : Nat.Prime 336683 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (2371, 1)]) (.cons p2 (.cons p71 (.cons p2371 .nil))) (by decide +kernel)
private theorem p1448410267 : Nat.Prime 1448410267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (239, 1), (336683, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p336683 .nil)))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p14071 : Nat.Prime 14071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 .nil))))) (by decide +kernel)
private theorem p1448412457 : Nat.Prime 1448412457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4289, 1), (14071, 1)]) (.cons p2 (.cons p3 (.cons p4289 (.cons p14071 .nil)))) (by decide +kernel)
private theorem row9513 : Covered 9513 9514 :=
  one (certified_pair (j:=9513) (d:=1095) p1448410267 p1448412457 (by decide +kernel))
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p13367 : Nat.Prime 13367 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p41 (.cons p163 .nil))) (by decide +kernel)
private theorem p1448715461 : Nat.Prime 1448715461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5419, 1), (13367, 1)]) (.cons p2 (.cons p5 (.cons p5419 (.cons p13367 .nil)))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p32717 : Nat.Prime 32717 :=
  certified_prime (a:=2) (f:=[(2, 2), (8179, 1)]) (.cons p2 (.cons p8179 .nil)) (by decide +kernel)
private theorem p196303 : Nat.Prime 196303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (32717, 1)]) (.cons p2 (.cons p3 (.cons p32717 .nil))) (by decide +kernel)
private theorem p17667271 : Nat.Prime 17667271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (196303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p196303 .nil)))) (by decide +kernel)
private theorem p1448716223 : Nat.Prime 1448716223 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (17667271, 1)]) (.cons p2 (.cons p41 (.cons p17667271 .nil))) (by decide +kernel)
private theorem row9514 : Covered 9514 9515 :=
  one (certified_pair (j:=9514) (d:=381) p1448715461 p1448716223 (by decide +kernel))
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13932887 : Nat.Prime 13932887 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (97, 1), (6529, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p6529 .nil)))) (by decide +kernel)
private theorem p1449020249 : Nat.Prime 1449020249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (13932887, 1)]) (.cons p2 (.cons p13 (.cons p13932887 .nil))) (by decide +kernel)
private theorem p13932889 : Nat.Prime 13932889 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (31, 1), (61, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p61 (.cons p307 .nil))))) (by decide +kernel)
private theorem p724510229 : Nat.Prime 724510229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (13932889, 1)]) (.cons p2 (.cons p13 (.cons p13932889 .nil))) (by decide +kernel)
private theorem p1449020459 : Nat.Prime 1449020459 :=
  certified_prime (a:=2) (f:=[(2, 1), (724510229, 1)]) (.cons p2 (.cons p724510229 .nil)) (by decide +kernel)
private theorem row9515 : Covered 9515 9516 :=
  one (certified_pair (j:=9515) (d:=105) p1449020249 p1449020459 (by decide +kernel))
private theorem p1449324397 : Nat.Prime 1449324397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 2), (211, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p17393 : Nat.Prime 17393 :=
  certified_prime (a:=3) (f:=[(2, 4), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p974009 : Nat.Prime 974009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17393, 1)]) (.cons p2 (.cons p7 (.cons p17393 .nil))) (by decide +kernel)
private theorem p241554233 : Nat.Prime 241554233 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (974009, 1)]) (.cons p2 (.cons p31 (.cons p974009 .nil))) (by decide +kernel)
private theorem p1449325399 : Nat.Prime 1449325399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241554233, 1)]) (.cons p2 (.cons p3 (.cons p241554233 .nil))) (by decide +kernel)
private theorem row9516 : Covered 9516 9517 :=
  one (certified_pair (j:=9516) (d:=501) p1449324397 p1449325399 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2456999 : Nat.Prime 2456999 :=
  certified_prime (a:=17) (f:=[(2, 1), (23, 1), (31, 1), (1723, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p1449629411 : Nat.Prime 1449629411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (59, 1), (2456999, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p2456999 .nil)))) (by decide +kernel)
private theorem p22650461 : Nat.Prime 22650461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (31, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p31 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p45300923 : Nat.Prime 45300923 :=
  certified_prime (a:=2) (f:=[(2, 1), (22650461, 1)]) (.cons p2 (.cons p22650461 .nil)) (by decide +kernel)
private theorem p1449629537 : Nat.Prime 1449629537 :=
  certified_prime (a:=3) (f:=[(2, 5), (45300923, 1)]) (.cons p2 (.cons p45300923 .nil)) (by decide +kernel)
private theorem row9517 : Covered 9517 9518 :=
  one (certified_pair (j:=9517) (d:=63) p1449629411 p1449629537 (by decide +kernel))
private theorem p465319 : Nat.Prime 465319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p38156159 : Nat.Prime 38156159 :=
  certified_prime (a:=13) (f:=[(2, 1), (41, 1), (465319, 1)]) (.cons p2 (.cons p41 (.cons p465319 .nil))) (by decide +kernel)
private theorem p1449934043 : Nat.Prime 1449934043 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (38156159, 1)]) (.cons p2 (.cons p19 (.cons p38156159 .nil))) (by decide +kernel)
private theorem p47137 : Nat.Prime 47137 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p1449934121 : Nat.Prime 1449934121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (769, 1), (47137, 1)]) (.cons p2 (.cons p5 (.cons p769 (.cons p47137 .nil)))) (by decide +kernel)
private theorem row9518 : Covered 9518 9519 :=
  one (certified_pair (j:=9518) (d:=39) p1449934043 p1449934121 (by decide +kernel))
private theorem p1450238551 : Nat.Prime 1450238551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (23, 1), (79, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p79 (.cons p313 .nil))))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p120853241 : Nat.Prime 120853241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (59, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p59 (.cons p1249 .nil))))) (by decide +kernel)
private theorem p1450238893 : Nat.Prime 1450238893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (120853241, 1)]) (.cons p2 (.cons p3 (.cons p120853241 .nil))) (by decide +kernel)
private theorem row9519 : Covered 9519 9520 :=
  one (certified_pair (j:=9519) (d:=171) p1450238551 p1450238893 (by decide +kernel))
private theorem p1450543007 : Nat.Prime 1450543007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (109, 1), (191, 1), (3167, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p191 (.cons p3167 .nil))))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8627 : Nat.Prime 8627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p19 (.cons p227 .nil))) (by decide +kernel)
private theorem p1450543781 : Nat.Prime 1450543781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1201, 1), (8627, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1201 (.cons p8627 .nil))))) (by decide +kernel)
private theorem row9520 : Covered 9520 9521 :=
  one (certified_pair (j:=9520) (d:=387) p1450543007 p1450543781 (by decide +kernel))
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p145463 : Nat.Prime 145463 :=
  certified_prime (a:=5) (f:=[(2, 1), (257, 1), (283, 1)]) (.cons p2 (.cons p257 (.cons p283 .nil))) (by decide +kernel)
private theorem p1450847963 : Nat.Prime 1450847963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4987, 1), (145463, 1)]) (.cons p2 (.cons p4987 (.cons p145463 .nil))) (by decide +kernel)
private theorem p102461 : Nat.Prime 102461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3073831 : Nat.Prime 3073831 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (102461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p102461 .nil)))) (by decide +kernel)
private theorem p1450848233 : Nat.Prime 1450848233 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (3073831, 1)]) (.cons p2 (.cons p59 (.cons p3073831 .nil))) (by decide +kernel)
private theorem row9521 : Covered 9521 9522 :=
  one (certified_pair (j:=9521) (d:=135) p1450847963 p1450848233 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1451152771 : Nat.Prime 1451152771 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (373, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p373 (.cons p3163 .nil)))))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p1451152897 : Nat.Prime 1451152897 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (79, 1), (11959, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p11959 .nil)))) (by decide +kernel)
private theorem row9522 : Covered 9522 9523 :=
  one (certified_pair (j:=9522) (d:=63) p1451152771 p1451152897 (by decide +kernel))
private theorem p15269 : Nat.Prime 15269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p347 .nil))) (by decide +kernel)
private theorem p30539 : Nat.Prime 30539 :=
  certified_prime (a:=2) (f:=[(2, 1), (15269, 1)]) (.cons p2 (.cons p15269 .nil)) (by decide +kernel)
private theorem p1451457593 : Nat.Prime 1451457593 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (457, 1), (30539, 1)]) (.cons p2 (.cons p13 (.cons p457 (.cons p30539 .nil)))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p32119 : Nat.Prime 32119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1451457611 : Nat.Prime 1451457611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4519, 1), (32119, 1)]) (.cons p2 (.cons p5 (.cons p4519 (.cons p32119 .nil)))) (by decide +kernel)
private theorem row9523 : Covered 9523 9524 :=
  one (certified_pair (j:=9523) (d:=9) p1451457593 p1451457611 (by decide +kernel))
private theorem p1451762267 : Nat.Prime 1451762267 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (181, 1), (283, 1), (383, 1)]) (.cons p2 (.cons p37 (.cons p181 (.cons p283 (.cons p383 .nil))))) (by decide +kernel)
private theorem p10847 : Nat.Prime 10847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p25924331 : Nat.Prime 25924331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (239, 1), (10847, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p10847 .nil)))) (by decide +kernel)
private theorem p1451762537 : Nat.Prime 1451762537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (25924331, 1)]) (.cons p2 (.cons p7 (.cons p25924331 .nil))) (by decide +kernel)
private theorem row9524 : Covered 9524 9525 :=
  one (certified_pair (j:=9524) (d:=135) p1451762267 p1451762537 (by decide +kernel))
private theorem p4321627 : Nat.Prime 4321627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (167, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p167 (.cons p227 .nil))))) (by decide +kernel)
private theorem p17286509 : Nat.Prime 17286509 :=
  certified_prime (a:=2) (f:=[(2, 2), (4321627, 1)]) (.cons p2 (.cons p4321627 .nil)) (by decide +kernel)
private theorem p1452066757 : Nat.Prime 1452066757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17286509, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17286509 .nil)))) (by decide +kernel)
private theorem p184039 : Nat.Prime 184039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p829 .nil)))) (by decide +kernel)
private theorem p1452067711 : Nat.Prime 1452067711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (263, 1), (184039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 (.cons p184039 .nil))))) (by decide +kernel)
private theorem row9525 : Covered 9525 9526 :=
  one (certified_pair (j:=9525) (d:=477) p1452066757 p1452067711 (by decide +kernel))
private theorem p66089 : Nat.Prime 66089 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (751, 1)]) (.cons p2 (.cons p11 (.cons p751 .nil))) (by decide +kernel)
private theorem p8855927 : Nat.Prime 8855927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (66089, 1)]) (.cons p2 (.cons p67 (.cons p66089 .nil))) (by decide +kernel)
private theorem p1452372029 : Nat.Prime 1452372029 :=
  certified_prime (a:=3) (f:=[(2, 2), (41, 1), (8855927, 1)]) (.cons p2 (.cons p41 (.cons p8855927 .nil))) (by decide +kernel)
private theorem p1461139 : Nat.Prime 1461139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1831 .nil))))) (by decide +kernel)
private theorem p1452372167 : Nat.Prime 1452372167 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (71, 1), (1461139, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p1461139 .nil)))) (by decide +kernel)
private theorem row9526 : Covered 9526 9527 :=
  one (certified_pair (j:=9526) (d:=69) p1452372029 p1452372167 (by decide +kernel))
private theorem p36316909 : Nat.Prime 36316909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 2), (1907, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p1452676361 : Nat.Prime 1452676361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (36316909, 1)]) (.cons p2 (.cons p5 (.cons p36316909 .nil))) (by decide +kernel)
private theorem p16903 : Nat.Prime 16903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p1452677627 : Nat.Prime 1452677627 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (443, 1), (16903, 1)]) (.cons p2 (.cons p97 (.cons p443 (.cons p16903 .nil)))) (by decide +kernel)
private theorem row9527 : Covered 9527 9528 :=
  one (certified_pair (j:=9527) (d:=633) p1452676361 p1452677627 (by decide +kernel))
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p85661 : Nat.Prime 85661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4283, 1)]) (.cons p2 (.cons p5 (.cons p4283 .nil))) (by decide +kernel)
private theorem p1452981883 : Nat.Prime 1452981883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (257, 1), (85661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p257 (.cons p85661 .nil))))) (by decide +kernel)
private theorem p1452981961 : Nat.Prime 1452981961 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (89, 1), (101, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p101 (.cons p449 .nil)))))) (by decide +kernel)
private theorem row9528 : Covered 9528 9529 :=
  one (certified_pair (j:=9528) (d:=39) p1452981883 p1452981961 (by decide +kernel))
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p1453286567 : Nat.Prime 1453286567 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (1979, 1), (8539, 1)]) (.cons p2 (.cons p43 (.cons p1979 (.cons p8539 .nil)))) (by decide +kernel)
private theorem p488993 : Nat.Prime 488993 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1453287197 : Nat.Prime 1453287197 :=
  certified_prime (a:=2) (f:=[(2, 2), (743, 1), (488993, 1)]) (.cons p2 (.cons p743 (.cons p488993 .nil))) (by decide +kernel)
private theorem row9529 : Covered 9529 9530 :=
  one (certified_pair (j:=9529) (d:=315) p1453286567 p1453287197 (by decide +kernel))
private theorem p31891 : Nat.Prime 31891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p1453591781 : Nat.Prime 1453591781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (53, 1), (31891, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p53 (.cons p31891 .nil))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p1453591967 : Nat.Prime 1453591967 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (1973, 1), (4139, 1)]) (.cons p2 (.cons p89 (.cons p1973 (.cons p4139 .nil)))) (by decide +kernel)
private theorem row9530 : Covered 9530 9531 :=
  one (certified_pair (j:=9530) (d:=93) p1453591781 p1453591967 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p49993 : Nat.Prime 49993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2083, 1)]) (.cons p2 (.cons p3 (.cons p2083 .nil))) (by decide +kernel)
private theorem p1453896427 : Nat.Prime 1453896427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (131, 1), (49993, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p131 (.cons p49993 .nil))))) (by decide +kernel)
private theorem p9043 : Nat.Prime 9043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1453897369 : Nat.Prime 1453897369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (29, 1), (9043, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p9043 .nil)))))) (by decide +kernel)
private theorem row9531 : Covered 9531 9532 :=
  one (certified_pair (j:=9531) (d:=471) p1453896427 p1453897369 (by decide +kernel))
private theorem p1454201321 : Nat.Prime 1454201321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (13, 1), (31, 1), (59, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p31 (.cons p59 (.cons p139 .nil))))))) (by decide +kernel)
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p108377 : Nat.Prime 108377 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1454202587 : Nat.Prime 1454202587 :=
  certified_prime (a:=2) (f:=[(2, 1), (6709, 1), (108377, 1)]) (.cons p2 (.cons p6709 (.cons p108377 .nil))) (by decide +kernel)
private theorem row9532 : Covered 9532 9533 :=
  one (certified_pair (j:=9532) (d:=633) p1454201321 p1454202587 (by decide +kernel))
private theorem p1454506853 : Nat.Prime 1454506853 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (71, 1), (97, 1), (1427, 1)]) (.cons p2 (.cons p37 (.cons p71 (.cons p97 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1454507231 : Nat.Prime 1454507231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (2843, 1), (4651, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2843 (.cons p4651 .nil))))) (by decide +kernel)
private theorem row9533 : Covered 9533 9534 :=
  one (certified_pair (j:=9533) (d:=189) p1454506853 p1454507231 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p242468627 : Nat.Prime 242468627 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (541, 1), (809, 1)]) (.cons p2 (.cons p277 (.cons p541 (.cons p809 .nil)))) (by decide +kernel)
private theorem p1454811763 : Nat.Prime 1454811763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (242468627, 1)]) (.cons p2 (.cons p3 (.cons p242468627 .nil))) (by decide +kernel)
private theorem p1454812561 : Nat.Prime 1454812561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (23, 1), (59, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p59 (.cons p1489 .nil)))))) (by decide +kernel)
private theorem row9534 : Covered 9534 9535 :=
  one (certified_pair (j:=9534) (d:=399) p1454811763 p1454812561 (by decide +kernel))
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p23813 : Nat.Prime 23813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5953, 1)]) (.cons p2 (.cons p5953 .nil)) (by decide +kernel)
private theorem p30553 : Nat.Prime 30553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1455117179 : Nat.Prime 1455117179 :=
  certified_prime (a:=2) (f:=[(2, 1), (23813, 1), (30553, 1)]) (.cons p2 (.cons p23813 (.cons p30553 .nil))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p1455117449 : Nat.Prime 1455117449 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (23, 1), (157, 1), (2963, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p157 (.cons p2963 .nil))))) (by decide +kernel)
private theorem row9535 : Covered 9535 9536 :=
  one (certified_pair (j:=9535) (d:=135) p1455117179 p1455117449 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p49939 : Nat.Prime 49939 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p727711109 : Nat.Prime 727711109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3643, 1), (49939, 1)]) (.cons p2 (.cons p3643 (.cons p49939 .nil))) (by decide +kernel)
private theorem p1455422219 : Nat.Prime 1455422219 :=
  certified_prime (a:=2) (f:=[(2, 1), (727711109, 1)]) (.cons p2 (.cons p727711109 .nil)) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1455422777 : Nat.Prime 1455422777 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (311, 1), (8731, 1)]) (.cons p2 (.cons p67 (.cons p311 (.cons p8731 .nil)))) (by decide +kernel)
private theorem row9536 : Covered 9536 9537 :=
  one (certified_pair (j:=9536) (d:=279) p1455422219 p1455422777 (by decide +kernel))
private theorem p212081 : Nat.Prime 212081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p241 .nil)))) (by decide +kernel)
private theorem p424163 : Nat.Prime 424163 :=
  certified_prime (a:=2) (f:=[(2, 1), (212081, 1)]) (.cons p2 (.cons p212081 .nil)) (by decide +kernel)
private theorem p1455727417 : Nat.Prime 1455727417 :=
  certified_prime (a:=20) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (424163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p424163 .nil))))) (by decide +kernel)
private theorem p36457 : Nat.Prime 36457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1455728011 : Nat.Prime 1455728011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 3), (36457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p36457 .nil))))) (by decide +kernel)
private theorem row9537 : Covered 9537 9538 :=
  one (certified_pair (j:=9537) (d:=297) p1455727417 p1455728011 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p71761 : Nat.Prime 71761 :=
  certified_prime (a:=44) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1456030691 : Nat.Prime 1456030691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2029, 1), (71761, 1)]) (.cons p2 (.cons p5 (.cons p2029 (.cons p71761 .nil)))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1456035233 : Nat.Prime 1456035233 :=
  certified_prime (a:=3) (f:=[(2, 5), (193, 1), (431, 1), (547, 1)]) (.cons p2 (.cons p193 (.cons p431 (.cons p547 .nil)))) (by decide +kernel)
private theorem row9538 : Covered 9538 9539 :=
  one (certified_pair (j:=9538) (d:=2271) p1456030691 p1456035233 (by decide +kernel))
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p66197191 : Nat.Prime 66197191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (347, 1), (6359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 (.cons p6359 .nil))))) (by decide +kernel)
private theorem p1456338203 : Nat.Prime 1456338203 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (66197191, 1)]) (.cons p2 (.cons p11 (.cons p66197191 .nil))) (by decide +kernel)
private theorem p231901 : Nat.Prime 231901 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 .nil)))) (by decide +kernel)
private theorem p1456338281 : Nat.Prime 1456338281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (157, 1), (231901, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p231901 .nil)))) (by decide +kernel)
private theorem row9539 : Covered 9539 9540 :=
  one (certified_pair (j:=9539) (d:=39) p1456338203 p1456338281 (by decide +kernel))
private theorem p13751 : Nat.Prime 13751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p1456643431 : Nat.Prime 1456643431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (107, 1), (13751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 (.cons p13751 .nil)))))) (by decide +kernel)
private theorem p29033 : Nat.Prime 29033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (191, 1)]) (.cons p2 (.cons p19 (.cons p191 .nil))) (by decide +kernel)
private theorem p1456643677 : Nat.Prime 1456643677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (113, 1), (29033, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p113 (.cons p29033 .nil))))) (by decide +kernel)
private theorem row9540 : Covered 9540 9541 :=
  one (certified_pair (j:=9540) (d:=123) p1456643431 p1456643677 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p136777 : Nat.Prime 136777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p139 .nil)))) (by decide +kernel)
private theorem p728474303 : Nat.Prime 728474303 :=
  certified_prime (a:=5) (f:=[(2, 1), (2663, 1), (136777, 1)]) (.cons p2 (.cons p2663 (.cons p136777 .nil))) (by decide +kernel)
private theorem p1456948607 : Nat.Prime 1456948607 :=
  certified_prime (a:=5) (f:=[(2, 1), (728474303, 1)]) (.cons p2 (.cons p728474303 .nil)) (by decide +kernel)
private theorem p5471 : Nat.Prime 5471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p364237297 : Nat.Prime 364237297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (73, 1), (5471, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p5471 .nil))))) (by decide +kernel)
private theorem p1456949189 : Nat.Prime 1456949189 :=
  certified_prime (a:=2) (f:=[(2, 2), (364237297, 1)]) (.cons p2 (.cons p364237297 .nil)) (by decide +kernel)
private theorem row9541 : Covered 9541 9542 :=
  one (certified_pair (j:=9541) (d:=291) p1456948607 p1456949189 (by decide +kernel))
private theorem p159437 : Nat.Prime 159437 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1733, 1)]) (.cons p2 (.cons p23 (.cons p1733 .nil))) (by decide +kernel)
private theorem p1457254181 : Nat.Prime 1457254181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (457, 1), (159437, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p159437 .nil)))) (by decide +kernel)
private theorem p40583 : Nat.Prime 40583 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (197, 1)]) (.cons p2 (.cons p103 (.cons p197 .nil))) (by decide +kernel)
private theorem p728627183 : Nat.Prime 728627183 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (191, 1), (40583, 1)]) (.cons p2 (.cons p47 (.cons p191 (.cons p40583 .nil)))) (by decide +kernel)
private theorem p1457254367 : Nat.Prime 1457254367 :=
  certified_prime (a:=5) (f:=[(2, 1), (728627183, 1)]) (.cons p2 (.cons p728627183 .nil)) (by decide +kernel)
private theorem row9542 : Covered 9542 9543 :=
  one (certified_pair (j:=9542) (d:=93) p1457254181 p1457254367 (by decide +kernel))
private theorem p34703791 : Nat.Prime 34703791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (103, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p1021 .nil)))))) (by decide +kernel)
private theorem p1457559223 : Nat.Prime 1457559223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (34703791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p34703791 .nil)))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p1056203 : Nat.Prime 1056203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (2039, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p1457560141 : Nat.Prime 1457560141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (1056203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1056203 .nil))))) (by decide +kernel)
private theorem row9543 : Covered 9543 9544 :=
  one (certified_pair (j:=9543) (d:=459) p1457559223 p1457560141 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p282313 : Nat.Prime 282313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (1307, 1)]) (.cons p2 (.cons p3 (.cons p1307 .nil))) (by decide +kernel)
private theorem p1457864333 : Nat.Prime 1457864333 :=
  certified_prime (a:=2) (f:=[(2, 2), (1291, 1), (282313, 1)]) (.cons p2 (.cons p1291 (.cons p282313 .nil))) (by decide +kernel)
private theorem p283631 : Nat.Prime 283631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (113, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p251 .nil)))) (by decide +kernel)
private theorem p567263 : Nat.Prime 567263 :=
  certified_prime (a:=5) (f:=[(2, 1), (283631, 1)]) (.cons p2 (.cons p283631 .nil)) (by decide +kernel)
private theorem p1457865911 : Nat.Prime 1457865911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (257, 1), (567263, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p567263 .nil)))) (by decide +kernel)
private theorem row9544 : Covered 9544 9545 :=
  one (certified_pair (j:=9544) (d:=789) p1457864333 p1457865911 (by decide +kernel))
private theorem p11239 : Nat.Prime 11239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p64871 : Nat.Prime 64871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p1458170339 : Nat.Prime 1458170339 :=
  certified_prime (a:=2) (f:=[(2, 1), (11239, 1), (64871, 1)]) (.cons p2 (.cons p11239 (.cons p64871 .nil))) (by decide +kernel)
private theorem p10151 : Nat.Prime 10151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1458170849 : Nat.Prime 1458170849 :=
  certified_prime (a:=3) (f:=[(2, 5), (67, 2), (10151, 1)]) (.cons p2 (.cons p67 (.cons p10151 .nil))) (by decide +kernel)
private theorem row9545 : Covered 9545 9546 :=
  one (certified_pair (j:=9545) (d:=255) p1458170339 p1458170849 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p41903 : Nat.Prime 41903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1458475819 : Nat.Prime 1458475819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5801, 1), (41903, 1)]) (.cons p2 (.cons p3 (.cons p5801 (.cons p41903 .nil)))) (by decide +kernel)
private theorem p72953 : Nat.Prime 72953 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (829, 1)]) (.cons p2 (.cons p11 (.cons p829 .nil))) (by decide +kernel)
private theorem p1458476377 : Nat.Prime 1458476377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (17, 1), (72953, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p72953 .nil))))) (by decide +kernel)
private theorem row9546 : Covered 9546 9547 :=
  one (certified_pair (j:=9546) (d:=279) p1458475819 p1458476377 (by decide +kernel))
private theorem p34919 : Nat.Prime 34919 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p279353 : Nat.Prime 279353 :=
  certified_prime (a:=3) (f:=[(2, 3), (34919, 1)]) (.cons p2 (.cons p34919 .nil)) (by decide +kernel)
private theorem p1458781367 : Nat.Prime 1458781367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (373, 1), (279353, 1)]) (.cons p2 (.cons p7 (.cons p373 (.cons p279353 .nil)))) (by decide +kernel)
private theorem p37309 : Nat.Prime 37309 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (3109, 1)]) (.cons p2 (.cons p3 (.cons p3109 .nil))) (by decide +kernel)
private theorem p1458781901 : Nat.Prime 1458781901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (23, 1), (37309, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p37309 .nil))))) (by decide +kernel)
private theorem row9547 : Covered 9547 9548 :=
  one (certified_pair (j:=9547) (d:=267) p1458781367 p1458781901 (by decide +kernel))
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p16993 : Nat.Prime 16993 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1459086953 : Nat.Prime 1459086953 :=
  certified_prime (a:=3) (f:=[(2, 3), (10733, 1), (16993, 1)]) (.cons p2 (.cons p10733 (.cons p16993 .nil))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p29181749 : Nat.Prime 29181749 :=
  certified_prime (a:=2) (f:=[(2, 2), (929, 1), (7853, 1)]) (.cons p2 (.cons p929 (.cons p7853 .nil))) (by decide +kernel)
private theorem p1459087451 : Nat.Prime 1459087451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29181749, 1)]) (.cons p2 (.cons p5 (.cons p29181749 .nil))) (by decide +kernel)
private theorem row9548 : Covered 9548 9549 :=
  one (certified_pair (j:=9548) (d:=249) p1459086953 p1459087451 (by decide +kernel))
private theorem p2432321 : Nat.Prime 2432321 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (11, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p691 .nil)))) (by decide +kernel)
private theorem p1459392601 : Nat.Prime 1459392601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (2432321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2432321 .nil)))) (by decide +kernel)
private theorem p13721 : Nat.Prime 13721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 3)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1459393003 : Nat.Prime 1459393003 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (19, 1), (311, 1), (13721, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p311 (.cons p13721 .nil))))) (by decide +kernel)
private theorem row9549 : Covered 9549 9550 :=
  one (certified_pair (j:=9549) (d:=201) p1459392601 p1459393003 (by decide +kernel))
private theorem p34763 : Nat.Prime 34763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p191 .nil)))) (by decide +kernel)
private theorem p1459698371 : Nat.Prime 1459698371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (19, 1), (34763, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p34763 .nil)))))) (by decide +kernel)
private theorem p495821 : Nat.Prime 495821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (1907, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p991643 : Nat.Prime 991643 :=
  certified_prime (a:=2) (f:=[(2, 1), (495821, 1)]) (.cons p2 (.cons p495821 .nil)) (by decide +kernel)
private theorem p1459698497 : Nat.Prime 1459698497 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (991643, 1)]) (.cons p2 (.cons p23 (.cons p991643 .nil))) (by decide +kernel)
private theorem row9550 : Covered 9550 9551 :=
  one (certified_pair (j:=9550) (d:=63) p1459698371 p1459698497 (by decide +kernel))
private theorem p1460004089 : Nat.Prime 1460004089 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (73, 1), (42373, 1)]) (.cons p2 (.cons p59 (.cons p73 (.cons p42373 .nil)))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p66363823 : Nat.Prime 66363823 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (7, 1), (193, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p1460004107 : Nat.Prime 1460004107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (66363823, 1)]) (.cons p2 (.cons p11 (.cons p66363823 .nil))) (by decide +kernel)
private theorem row9551 : Covered 9551 9552 :=
  one (certified_pair (j:=9551) (d:=9) p1460004089 p1460004107 (by decide +kernel))
private theorem p11987 : Nat.Prime 11987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p13 (.cons p461 .nil))) (by decide +kernel)
private theorem p287689 : Nat.Prime 287689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (11987, 1)]) (.cons p2 (.cons p3 (.cons p11987 .nil))) (by decide +kernel)
private theorem p5178403 : Nat.Prime 5178403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (287689, 1)]) (.cons p2 (.cons p3 (.cons p287689 .nil))) (by decide +kernel)
private theorem p1460309647 : Nat.Prime 1460309647 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (47, 1), (5178403, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p5178403 .nil)))) (by decide +kernel)
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1460309941 : Nat.Prime 1460309941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (593, 1), (13681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 (.cons p13681 .nil))))) (by decide +kernel)
private theorem row9552 : Covered 9552 9553 :=
  one (certified_pair (j:=9552) (d:=147) p1460309647 p1460309941 (by decide +kernel))
private theorem p233923 : Nat.Prime 233923 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (2999, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2999 .nil)))) (by decide +kernel)
private theorem p1460615213 : Nat.Prime 1460615213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (223, 1), (233923, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p233923 .nil)))) (by decide +kernel)
private theorem p3396781 : Nat.Prime 3396781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (113, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p167 .nil))))) (by decide +kernel)
private theorem p1460615831 : Nat.Prime 1460615831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (3396781, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p3396781 .nil)))) (by decide +kernel)
private theorem row9553 : Covered 9553 9554 :=
  one (certified_pair (j:=9553) (d:=309) p1460615213 p1460615831 (by decide +kernel))
private theorem p1663919 : Nat.Prime 1663919 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 2), (239, 1)]) (.cons p2 (.cons p59 (.cons p239 .nil))) (by decide +kernel)
private theorem p1460920883 : Nat.Prime 1460920883 :=
  certified_prime (a:=2) (f:=[(2, 1), (439, 1), (1663919, 1)]) (.cons p2 (.cons p439 (.cons p1663919 .nil))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p1460921681 : Nat.Prime 1460921681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (53, 1), (7331, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p53 (.cons p7331 .nil))))) (by decide +kernel)
private theorem row9554 : Covered 9554 9555 :=
  one (certified_pair (j:=9554) (d:=399) p1460920883 p1460921681 (by decide +kernel))
private theorem p1461226321 : Nat.Prime 1461226321 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 2), (5, 1), (1051, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1051 (.cons p1931 .nil))))) (by decide +kernel)
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p59443 : Nat.Prime 59443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9907, 1)]) (.cons p2 (.cons p3 (.cons p9907 .nil))) (by decide +kernel)
private theorem p1461227827 : Nat.Prime 1461227827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (241, 1), (59443, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p241 (.cons p59443 .nil))))) (by decide +kernel)
private theorem row9555 : Covered 9555 9556 :=
  one (certified_pair (j:=9555) (d:=753) p1461226321 p1461227827 (by decide +kernel))
private theorem p5373281 : Nat.Prime 5373281 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 (.cons p71 .nil))))) (by decide +kernel)
private theorem p1461532433 : Nat.Prime 1461532433 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (5373281, 1)]) (.cons p2 (.cons p17 (.cons p5373281 .nil))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1461533363 : Nat.Prime 1461533363 :=
  certified_prime (a:=2) (f:=[(2, 1), (383, 1), (563, 1), (3389, 1)]) (.cons p2 (.cons p383 (.cons p563 (.cons p3389 .nil)))) (by decide +kernel)
private theorem row9556 : Covered 9556 9557 :=
  one (certified_pair (j:=9556) (d:=465) p1461532433 p1461533363 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p25127 : Nat.Prime 25127 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (739, 1)]) (.cons p2 (.cons p17 (.cons p739 .nil))) (by decide +kernel)
private theorem p1461838607 : Nat.Prime 1461838607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1531, 1), (25127, 1)]) (.cons p2 (.cons p19 (.cons p1531 (.cons p25127 .nil)))) (by decide +kernel)
private theorem p9413 : Nat.Prime 9413 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p1461838901 : Nat.Prime 1461838901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1553, 1), (9413, 1)]) (.cons p2 (.cons p5 (.cons p1553 (.cons p9413 .nil)))) (by decide +kernel)
private theorem row9557 : Covered 9557 9558 :=
  one (certified_pair (j:=9557) (d:=147) p1461838607 p1461838901 (by decide +kernel))
private theorem p1462144051 : Nat.Prime 1462144051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (41, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 (.cons p43 (.cons p97 .nil))))))) (by decide +kernel)
private theorem p30461359 : Nat.Prime 30461359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (109, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p109 (.cons p991 .nil))))) (by decide +kernel)
private theorem p1462145233 : Nat.Prime 1462145233 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (30461359, 1)]) (.cons p2 (.cons p3 (.cons p30461359 .nil))) (by decide +kernel)
private theorem row9558 : Covered 9558 9559 :=
  one (certified_pair (j:=9558) (d:=591) p1462144051 p1462145233 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p136601 : Nat.Prime 136601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (683, 1)]) (.cons p2 (.cons p5 (.cons p683 .nil))) (by decide +kernel)
private theorem p1462450307 : Nat.Prime 1462450307 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (101, 1), (136601, 1)]) (.cons p2 (.cons p53 (.cons p101 (.cons p136601 .nil)))) (by decide +kernel)
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p2856349 : Nat.Prime 2856349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (7213, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7213 .nil)))) (by decide +kernel)
private theorem p11425397 : Nat.Prime 11425397 :=
  certified_prime (a:=2) (f:=[(2, 2), (2856349, 1)]) (.cons p2 (.cons p2856349 .nil)) (by decide +kernel)
private theorem p1462450817 : Nat.Prime 1462450817 :=
  certified_prime (a:=3) (f:=[(2, 7), (11425397, 1)]) (.cons p2 (.cons p11425397 .nil)) (by decide +kernel)
private theorem row9559 : Covered 9559 9560 :=
  one (certified_pair (j:=9559) (d:=255) p1462450307 p1462450817 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p31799 : Nat.Prime 31799 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (1223, 1)]) (.cons p2 (.cons p13 (.cons p1223 .nil))) (by decide +kernel)
private theorem p635981 : Nat.Prime 635981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31799, 1)]) (.cons p2 (.cons p5 (.cons p31799 .nil))) (by decide +kernel)
private theorem p1462756301 : Nat.Prime 1462756301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (23, 1), (635981, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p635981 .nil)))) (by decide +kernel)
private theorem p134593 : Nat.Prime 134593 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p731378363 : Nat.Prime 731378363 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (134593, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p134593 .nil))))) (by decide +kernel)
private theorem p1462756727 : Nat.Prime 1462756727 :=
  certified_prime (a:=5) (f:=[(2, 1), (731378363, 1)]) (.cons p2 (.cons p731378363 .nil)) (by decide +kernel)
private theorem row9560 : Covered 9560 9561 :=
  one (certified_pair (j:=9560) (d:=213) p1462756301 p1462756727 (by decide +kernel))
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p30431 : Nat.Prime 30431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1463061619 : Nat.Prime 1463061619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2671, 1), (30431, 1)]) (.cons p2 (.cons p3 (.cons p2671 (.cons p30431 .nil)))) (by decide +kernel)
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1463063377 : Nat.Prime 1463063377 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (47, 1), (101, 1), (6421, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p101 (.cons p6421 .nil))))) (by decide +kernel)
private theorem row9561 : Covered 9561 9562 :=
  one (certified_pair (j:=9561) (d:=879) p1463061619 p1463063377 (by decide +kernel))
private theorem p14633683 : Nat.Prime 14633683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (348421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p348421 .nil)))) (by decide +kernel)
private theorem p1463368301 : Nat.Prime 1463368301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (14633683, 1)]) (.cons p2 (.cons p5 (.cons p14633683 .nil))) (by decide +kernel)
private theorem p22721 : Nat.Prime 22721 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p71 .nil))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p32203 : Nat.Prime 32203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1789, 1)]) (.cons p2 (.cons p3 (.cons p1789 .nil))) (by decide +kernel)
private theorem p1463368727 : Nat.Prime 1463368727 :=
  certified_prime (a:=5) (f:=[(2, 1), (22721, 1), (32203, 1)]) (.cons p2 (.cons p22721 (.cons p32203 .nil))) (by decide +kernel)
private theorem row9562 : Covered 9562 9563 :=
  one (certified_pair (j:=9562) (d:=213) p1463368301 p1463368727 (by decide +kernel))
private theorem p18793 : Nat.Prime 18793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p19471 : Nat.Prime 19471 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p1463674013 : Nat.Prime 1463674013 :=
  certified_prime (a:=2) (f:=[(2, 2), (18793, 1), (19471, 1)]) (.cons p2 (.cons p18793 (.cons p19471 .nil))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p146367511 : Nat.Prime 146367511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2113, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2113 (.cons p2309 .nil))))) (by decide +kernel)
private theorem p1463675111 : Nat.Prime 1463675111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (146367511, 1)]) (.cons p2 (.cons p5 (.cons p146367511 .nil))) (by decide +kernel)
private theorem row9563 : Covered 9563 9564 :=
  one (certified_pair (j:=9563) (d:=549) p1463674013 p1463675111 (by decide +kernel))
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p16266449 : Nat.Prime 16266449 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (29, 1), (3187, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p3187 .nil)))) (by decide +kernel)
private theorem p1463980411 : Nat.Prime 1463980411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (16266449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16266449 .nil)))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p9103 : Nat.Prime 9103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1463980873 : Nat.Prime 1463980873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (6701, 1), (9103, 1)]) (.cons p2 (.cons p3 (.cons p6701 (.cons p9103 .nil)))) (by decide +kernel)
private theorem row9564 : Covered 9564 9565 :=
  one (certified_pair (j:=9564) (d:=231) p1463980411 p1463980873 (by decide +kernel))
private theorem p103703 : Nat.Prime 103703 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (2729, 1)]) (.cons p2 (.cons p19 (.cons p2729 .nil))) (by decide +kernel)
private theorem p1464286361 : Nat.Prime 1464286361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (353, 1), (103703, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p103703 .nil)))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6152467 : Nat.Prime 6152467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p1861 .nil))))) (by decide +kernel)
private theorem p1464287147 : Nat.Prime 1464287147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (6152467, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p6152467 .nil)))) (by decide +kernel)
private theorem row9565 : Covered 9565 9566 :=
  one (certified_pair (j:=9565) (d:=393) p1464286361 p1464287147 (by decide +kernel))
private theorem p1464592889 : Nat.Prime 1464592889 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (107, 1), (109, 1), (1427, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p109 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p49627 : Nat.Prime 49627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (919, 1)]) (.cons p2 (.cons p3 (.cons p919 .nil))) (by decide +kernel)
private theorem p1687319 : Nat.Prime 1687319 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (49627, 1)]) (.cons p2 (.cons p17 (.cons p49627 .nil))) (by decide +kernel)
private theorem p104613779 : Nat.Prime 104613779 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1687319, 1)]) (.cons p2 (.cons p31 (.cons p1687319 .nil))) (by decide +kernel)
private theorem p1464592907 : Nat.Prime 1464592907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (104613779, 1)]) (.cons p2 (.cons p7 (.cons p104613779 .nil))) (by decide +kernel)
private theorem row9566 : Covered 9566 9567 :=
  one (certified_pair (j:=9566) (d:=9) p1464592889 p1464592907 (by decide +kernel))
private theorem p78203 : Nat.Prime 78203 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (641, 1)]) (.cons p2 (.cons p61 (.cons p641 .nil))) (by decide +kernel)
private theorem p1464898597 : Nat.Prime 1464898597 :=
  certified_prime (a:=29) (f:=[(2, 2), (3, 1), (7, 1), (223, 1), (78203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 (.cons p78203 .nil))))) (by decide +kernel)
private theorem p1464899551 : Nat.Prime 1464899551 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (107, 2), (853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p853 .nil))))) (by decide +kernel)
private theorem row9567 : Covered 9567 9568 :=
  one (certified_pair (j:=9567) (d:=477) p1464898597 p1464899551 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p511237 : Nat.Prime 511237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p1465205243 : Nat.Prime 1465205243 :=
  certified_prime (a:=2) (f:=[(2, 1), (1433, 1), (511237, 1)]) (.cons p2 (.cons p1433 (.cons p511237 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p36630133 : Nat.Prime 36630133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (29, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p1367 .nil)))))) (by decide +kernel)
private theorem p1465205321 : Nat.Prime 1465205321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (36630133, 1)]) (.cons p2 (.cons p5 (.cons p36630133 .nil))) (by decide +kernel)
private theorem row9568 : Covered 9568 9569 :=
  one (certified_pair (j:=9568) (d:=39) p1465205243 p1465205321 (by decide +kernel))
private theorem p11677 : Nat.Prime 11677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1237763 : Nat.Prime 1237763 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (11677, 1)]) (.cons p2 (.cons p53 (.cons p11677 .nil))) (by decide +kernel)
private theorem p91594463 : Nat.Prime 91594463 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (1237763, 1)]) (.cons p2 (.cons p37 (.cons p1237763 .nil))) (by decide +kernel)
private theorem p183188927 : Nat.Prime 183188927 :=
  certified_prime (a:=5) (f:=[(2, 1), (91594463, 1)]) (.cons p2 (.cons p91594463 .nil)) (by decide +kernel)
private theorem p1465511417 : Nat.Prime 1465511417 :=
  certified_prime (a:=3) (f:=[(2, 3), (183188927, 1)]) (.cons p2 (.cons p183188927 .nil)) (by decide +kernel)
private theorem p35531 : Nat.Prime 35531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1465511627 : Nat.Prime 1465511627 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (503, 1), (35531, 1)]) (.cons p2 (.cons p41 (.cons p503 (.cons p35531 .nil)))) (by decide +kernel)
private theorem row9569 : Covered 9569 9570 :=
  one (certified_pair (j:=9569) (d:=105) p1465511417 p1465511627 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p23099 : Nat.Prime 23099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11549, 1)]) (.cons p2 (.cons p11549 .nil)) (by decide +kernel)
private theorem p46199 : Nat.Prime 46199 :=
  certified_prime (a:=17) (f:=[(2, 1), (23099, 1)]) (.cons p2 (.cons p23099 .nil)) (by decide +kernel)
private theorem p92399 : Nat.Prime 92399 :=
  certified_prime (a:=13) (f:=[(2, 1), (46199, 1)]) (.cons p2 (.cons p46199 .nil)) (by decide +kernel)
private theorem p1465817737 : Nat.Prime 1465817737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (661, 1), (92399, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p92399 .nil)))) (by decide +kernel)
private theorem p22159 : Nat.Prime 22159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1231, 1)]) (.cons p2 (.cons p3 (.cons p1231 .nil))) (by decide +kernel)
private theorem p1465817851 : Nat.Prime 1465817851 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 2), (7, 2), (22159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p22159 .nil))))) (by decide +kernel)
private theorem row9570 : Covered 9570 9571 :=
  one (certified_pair (j:=9570) (d:=57) p1465817737 p1465817851 (by decide +kernel))
private theorem p26180783 : Nat.Prime 26180783 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (173, 1), (4451, 1)]) (.cons p2 (.cons p17 (.cons p173 (.cons p4451 .nil)))) (by decide +kernel)
private theorem p1466123849 : Nat.Prime 1466123849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (26180783, 1)]) (.cons p2 (.cons p7 (.cons p26180783 .nil))) (by decide +kernel)
private theorem p2319817 : Nat.Prime 2319817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (163, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p593 .nil)))) (by decide +kernel)
private theorem p733062173 : Nat.Prime 733062173 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (2319817, 1)]) (.cons p2 (.cons p79 (.cons p2319817 .nil))) (by decide +kernel)
private theorem p1466124347 : Nat.Prime 1466124347 :=
  certified_prime (a:=2) (f:=[(2, 1), (733062173, 1)]) (.cons p2 (.cons p733062173 .nil)) (by decide +kernel)
private theorem row9571 : Covered 9571 9572 :=
  one (certified_pair (j:=9571) (d:=249) p1466123849 p1466124347 (by decide +kernel))
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p5237251 : Nat.Prime 5237251 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 3), (6983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6983 .nil)))) (by decide +kernel)
private theorem p1466430281 : Nat.Prime 1466430281 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (5237251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5237251 .nil)))) (by decide +kernel)
private theorem p919969 : Nat.Prime 919969 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (37, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1466430587 : Nat.Prime 1466430587 :=
  certified_prime (a:=2) (f:=[(2, 1), (797, 1), (919969, 1)]) (.cons p2 (.cons p797 (.cons p919969 .nil))) (by decide +kernel)
private theorem row9572 : Covered 9572 9573 :=
  one (certified_pair (j:=9572) (d:=153) p1466430281 p1466430587 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p61114033 : Nat.Prime 61114033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (3191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p3191 .nil))))) (by decide +kernel)
private theorem p1466736793 : Nat.Prime 1466736793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (61114033, 1)]) (.cons p2 (.cons p3 (.cons p61114033 .nil))) (by decide +kernel)
private theorem p1466736811 : Nat.Prime 1466736811 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (317, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p317 (.cons p2003 .nil))))))) (by decide +kernel)
private theorem row9573 : Covered 9573 9574 :=
  one (certified_pair (j:=9573) (d:=9) p1466736793 p1466736811 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p32533 : Nat.Prime 32533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p1467043103 : Nat.Prime 1467043103 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3221, 1), (32533, 1)]) (.cons p2 (.cons p7 (.cons p3221 (.cons p32533 .nil)))) (by decide +kernel)
private theorem p505877 : Nat.Prime 505877 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (29, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1467043301 : Nat.Prime 1467043301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (505877, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p505877 .nil)))) (by decide +kernel)
private theorem row9574 : Covered 9574 9575 :=
  one (certified_pair (j:=9574) (d:=99) p1467043103 p1467043301 (by decide +kernel))
private theorem p74161 : Nat.Prime 74161 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1467349547 : Nat.Prime 1467349547 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (761, 1), (74161, 1)]) (.cons p2 (.cons p13 (.cons p761 (.cons p74161 .nil)))) (by decide +kernel)
private theorem p70141 : Nat.Prime 70141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p167 .nil))))) (by decide +kernel)
private theorem p1467349721 : Nat.Prime 1467349721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (523, 1), (70141, 1)]) (.cons p2 (.cons p5 (.cons p523 (.cons p70141 .nil)))) (by decide +kernel)
private theorem row9575 : Covered 9575 9576 :=
  one (certified_pair (j:=9575) (d:=87) p1467349547 p1467349721 (by decide +kernel))
private theorem p579643 : Nat.Prime 579643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p373 .nil))))) (by decide +kernel)
private theorem p1467656077 : Nat.Prime 1467656077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (211, 1), (579643, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p579643 .nil)))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p1467656119 : Nat.Prime 1467656119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (3323, 1), (8179, 1)]) (.cons p2 (.cons p3 (.cons p3323 (.cons p8179 .nil)))) (by decide +kernel)
private theorem row9576 : Covered 9576 9577 :=
  one (certified_pair (j:=9576) (d:=21) p1467656077 p1467656119 (by decide +kernel))
private theorem p20269 : Nat.Prime 20269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p1467962057 : Nat.Prime 1467962057 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (823, 1), (20269, 1)]) (.cons p2 (.cons p11 (.cons p823 (.cons p20269 .nil)))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p314339 : Nat.Prime 314339 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (2153, 1)]) (.cons p2 (.cons p73 (.cons p2153 .nil))) (by decide +kernel)
private theorem p1467963131 : Nat.Prime 1467963131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (467, 1), (314339, 1)]) (.cons p2 (.cons p5 (.cons p467 (.cons p314339 .nil)))) (by decide +kernel)
private theorem row9577 : Covered 9577 9578 :=
  one (certified_pair (j:=9577) (d:=537) p1467962057 p1467963131 (by decide +kernel))
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p33391 : Nat.Prime 33391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1468269053 : Nat.Prime 1468269053 :=
  certified_prime (a:=2) (f:=[(2, 2), (10993, 1), (33391, 1)]) (.cons p2 (.cons p10993 (.cons p33391 .nil))) (by decide +kernel)
private theorem p3123977 : Nat.Prime 3123977 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (4943, 1)]) (.cons p2 (.cons p79 (.cons p4943 .nil))) (by decide +kernel)
private theorem p1468269191 : Nat.Prime 1468269191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (47, 1), (3123977, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p3123977 .nil)))) (by decide +kernel)
private theorem row9578 : Covered 9578 9579 :=
  one (certified_pair (j:=9578) (d:=69) p1468269053 p1468269191 (by decide +kernel))
private theorem p1468575601 : Nat.Prime 1468575601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (17, 1), (193, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p193 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p1468575763 : Nat.Prime 1468575763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (733, 1), (2549, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p733 (.cons p2549 .nil))))) (by decide +kernel)
private theorem row9579 : Covered 9579 9580 :=
  one (certified_pair (j:=9579) (d:=81) p1468575601 p1468575763 (by decide +kernel))
private theorem p1468882241 : Nat.Prime 1468882241 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (7, 1), (37, 2), (479, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p479 .nil))))) (by decide +kernel)
private theorem p25325557 : Nat.Prime 25325557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (277, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p277 (.cons p401 .nil))))) (by decide +kernel)
private theorem p1468882307 : Nat.Prime 1468882307 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (25325557, 1)]) (.cons p2 (.cons p29 (.cons p25325557 .nil))) (by decide +kernel)
private theorem row9580 : Covered 9580 9581 :=
  one (certified_pair (j:=9580) (d:=33) p1468882241 p1468882307 (by decide +kernel))
private theorem p11848297 : Nat.Prime 11848297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1), (4793, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p4793 .nil)))) (by decide +kernel)
private theorem p1469188829 : Nat.Prime 1469188829 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (11848297, 1)]) (.cons p2 (.cons p31 (.cons p11848297 .nil))) (by decide +kernel)
private theorem p10111 : Nat.Prime 10111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1469188967 : Nat.Prime 1469188967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (97, 1), (107, 1), (10111, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p107 (.cons p10111 .nil))))) (by decide +kernel)
private theorem row9581 : Covered 9581 9582 :=
  one (certified_pair (j:=9581) (d:=69) p1469188829 p1469188967 (by decide +kernel))
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p1469495497 : Nat.Prime 1469495497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (197, 1), (6343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p6343 .nil))))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p1469495611 : Nat.Prime 1469495611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (1061, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1061 (.cons p1399 .nil)))))) (by decide +kernel)
private theorem row9582 : Covered 9582 9583 :=
  one (certified_pair (j:=9582) (d:=57) p1469495497 p1469495611 (by decide +kernel))
private theorem p1469802077 : Nat.Prime 1469802077 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1), (107, 1), (2963, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p107 (.cons p2963 .nil))))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p314329 : Nat.Prime 314329 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p734901203 : Nat.Prime 734901203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1), (314329, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p314329 .nil)))) (by decide +kernel)
private theorem p1469802407 : Nat.Prime 1469802407 :=
  certified_prime (a:=5) (f:=[(2, 1), (734901203, 1)]) (.cons p2 (.cons p734901203 .nil)) (by decide +kernel)
private theorem row9583 : Covered 9583 9584 :=
  one (certified_pair (j:=9583) (d:=165) p1469802077 p1469802407 (by decide +kernel))
private theorem p735054431 : Nat.Prime 735054431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (613, 1), (991, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p613 (.cons p991 .nil))))) (by decide +kernel)
private theorem p1470108863 : Nat.Prime 1470108863 :=
  certified_prime (a:=5) (f:=[(2, 1), (735054431, 1)]) (.cons p2 (.cons p735054431 .nil)) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p10500779 : Nat.Prime 10500779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1931, 1), (2719, 1)]) (.cons p2 (.cons p1931 (.cons p2719 .nil))) (by decide +kernel)
private theorem p1470109061 : Nat.Prime 1470109061 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (10500779, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10500779 .nil)))) (by decide +kernel)
private theorem row9584 : Covered 9584 9585 :=
  one (certified_pair (j:=9584) (d:=99) p1470108863 p1470109061 (by decide +kernel))
private theorem p29311 : Nat.Prime 29311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p977 .nil)))) (by decide +kernel)
private theorem p1470415627 : Nat.Prime 1470415627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (929, 1), (29311, 1)]) (.cons p2 (.cons p3 (.cons p929 (.cons p29311 .nil)))) (by decide +kernel)
private theorem p1470415801 : Nat.Prime 1470415801 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (41, 1), (8539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p8539 .nil)))))) (by decide +kernel)
private theorem row9585 : Covered 9585 9586 :=
  one (certified_pair (j:=9585) (d:=87) p1470415627 p1470415801 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p735361223 : Nat.Prime 735361223 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (1787, 1), (3373, 1)]) (.cons p2 (.cons p61 (.cons p1787 (.cons p3373 .nil)))) (by decide +kernel)
private theorem p1470722447 : Nat.Prime 1470722447 :=
  certified_prime (a:=5) (f:=[(2, 1), (735361223, 1)]) (.cons p2 (.cons p735361223 .nil)) (by decide +kernel)
private theorem p453367 : Nat.Prime 453367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (89, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1470722549 : Nat.Prime 1470722549 :=
  certified_prime (a:=2) (f:=[(2, 2), (811, 1), (453367, 1)]) (.cons p2 (.cons p811 (.cons p453367 .nil))) (by decide +kernel)
private theorem row9586 : Covered 9586 9587 :=
  one (certified_pair (j:=9586) (d:=51) p1470722447 p1470722549 (by decide +kernel))
private theorem p241469 : Nat.Prime 241469 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1471029149 : Nat.Prime 1471029149 :=
  certified_prime (a:=2) (f:=[(2, 2), (1523, 1), (241469, 1)]) (.cons p2 (.cons p1523 (.cons p241469 .nil))) (by decide +kernel)
private theorem p87697 : Nat.Prime 87697 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 3), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1471029479 : Nat.Prime 1471029479 :=
  certified_prime (a:=17) (f:=[(2, 1), (8387, 1), (87697, 1)]) (.cons p2 (.cons p8387 (.cons p87697 .nil))) (by decide +kernel)
private theorem row9587 : Covered 9587 9588 :=
  one (certified_pair (j:=9587) (d:=165) p1471029149 p1471029479 (by decide +kernel))
private theorem p2427947 : Nat.Prime 2427947 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (18119, 1)]) (.cons p2 (.cons p67 (.cons p18119 .nil))) (by decide +kernel)
private theorem p1471335883 : Nat.Prime 1471335883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (2427947, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p2427947 .nil)))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p92189 : Nat.Prime 92189 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1213, 1)]) (.cons p2 (.cons p19 (.cons p1213 .nil))) (by decide +kernel)
private theorem p1471336441 : Nat.Prime 1471336441 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (19, 1), (92189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p92189 .nil)))))) (by decide +kernel)
private theorem row9588 : Covered 9588 9589 :=
  one (certified_pair (j:=9588) (d:=279) p1471335883 p1471336441 (by decide +kernel))
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1471642121 : Nat.Prime 1471642121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (23, 1), (29, 1), (4243, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p29 (.cons p4243 .nil)))))) (by decide +kernel)
private theorem p12471559 : Nat.Prime 12471559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (233, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 (.cons p811 .nil))))) (by decide +kernel)
private theorem p1471643963 : Nat.Prime 1471643963 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (12471559, 1)]) (.cons p2 (.cons p59 (.cons p12471559 .nil))) (by decide +kernel)
private theorem row9589 : Covered 9589 9590 :=
  one (certified_pair (j:=9589) (d:=921) p1471642121 p1471643963 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1471949951 : Nat.Prime 1471949951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (19, 1), (461, 1), (3361, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p461 (.cons p3361 .nil))))) (by decide +kernel)
private theorem p1471949957 : Nat.Prime 1471949957 :=
  certified_prime (a:=2) (f:=[(2, 2), (19183, 2)]) (.cons p2 (.cons p19183 .nil)) (by decide +kernel)
private theorem row9590 : Covered 9590 9591 :=
  one (certified_pair (j:=9590) (d:=3) p1471949951 p1471949957 (by decide +kernel))
private theorem p1472256649 : Nat.Prime 1472256649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (19, 1), (197, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p197 (.cons p607 .nil))))) (by decide +kernel)
private theorem p7915361 : Nat.Prime 7915361 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (61, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p811 .nil)))) (by decide +kernel)
private theorem p1472257147 : Nat.Prime 1472257147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (7915361, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p7915361 .nil)))) (by decide +kernel)
private theorem row9591 : Covered 9591 9592 :=
  one (certified_pair (j:=9591) (d:=249) p1472256649 p1472257147 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p232853 : Nat.Prime 232853 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (2531, 1)]) (.cons p2 (.cons p23 (.cons p2531 .nil))) (by decide +kernel)
private theorem p1397119 : Nat.Prime 1397119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (232853, 1)]) (.cons p2 (.cons p3 (.cons p232853 .nil))) (by decide +kernel)
private theorem p1472563427 : Nat.Prime 1472563427 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (1397119, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p1397119 .nil)))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p317363 : Nat.Prime 317363 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (1483, 1)]) (.cons p2 (.cons p107 (.cons p1483 .nil))) (by decide +kernel)
private theorem p1472564321 : Nat.Prime 1472564321 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (29, 1), (317363, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p317363 .nil)))) (by decide +kernel)
private theorem row9592 : Covered 9592 9593 :=
  one (certified_pair (j:=9592) (d:=447) p1472563427 p1472564321 (by decide +kernel))
private theorem p5753401 : Nat.Prime 5753401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (43, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p223 .nil))))) (by decide +kernel)
private theorem p1472870657 : Nat.Prime 1472870657 :=
  certified_prime (a:=3) (f:=[(2, 8), (5753401, 1)]) (.cons p2 (.cons p5753401 .nil)) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p9181 : Nat.Prime 9181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1472871107 : Nat.Prime 1472871107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1637, 1), (9181, 1)]) (.cons p2 (.cons p7 (.cons p1637 (.cons p9181 .nil)))) (by decide +kernel)
private theorem row9593 : Covered 9593 9594 :=
  one (certified_pair (j:=9593) (d:=225) p1472870657 p1472871107 (by decide +kernel))
private theorem p1174783 : Nat.Prime 1174783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p337 .nil))))) (by decide +kernel)
private theorem p1473177883 : Nat.Prime 1473177883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (1174783, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1174783 .nil))))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1473177961 : Nat.Prime 1473177961 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (73, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p73 (.cons p1933 .nil)))))) (by decide +kernel)
private theorem row9594 : Covered 9594 9595 :=
  one (certified_pair (j:=9594) (d:=39) p1473177883 p1473177961 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p161957 : Nat.Prime 161957 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2131, 1)]) (.cons p2 (.cons p19 (.cons p2131 .nil))) (by decide +kernel)
private theorem p1473484787 : Nat.Prime 1473484787 :=
  certified_prime (a:=2) (f:=[(2, 1), (4549, 1), (161957, 1)]) (.cons p2 (.cons p4549 (.cons p161957 .nil))) (by decide +kernel)
private theorem p19699 : Nat.Prime 19699 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1473485201 : Nat.Prime 1473485201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (17, 1), (19699, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p19699 .nil))))) (by decide +kernel)
private theorem row9595 : Covered 9595 9596 :=
  one (certified_pair (j:=9595) (d:=207) p1473484787 p1473485201 (by decide +kernel))
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p105270833 : Nat.Prime 105270833 :=
  certified_prime (a:=3) (f:=[(2, 4), (1613, 1), (4079, 1)]) (.cons p2 (.cons p1613 (.cons p4079 .nil))) (by decide +kernel)
private theorem p1473791663 : Nat.Prime 1473791663 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (105270833, 1)]) (.cons p2 (.cons p7 (.cons p105270833 .nil))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1473792533 : Nat.Prime 1473792533 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2143, 1), (9049, 1)]) (.cons p2 (.cons p19 (.cons p2143 (.cons p9049 .nil)))) (by decide +kernel)
private theorem row9596 : Covered 9596 9597 :=
  one (certified_pair (j:=9596) (d:=435) p1473791663 p1473792533 (by decide +kernel))
private theorem p9929 : Nat.Prime 9929 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p73 .nil))) (by decide +kernel)
private theorem p1474099057 : Nat.Prime 1474099057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1031, 1), (9929, 1)]) (.cons p2 (.cons p3 (.cons p1031 (.cons p9929 .nil)))) (by decide +kernel)
private theorem p1474099411 : Nat.Prime 1474099411 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 2), (107, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p107 (.cons p227 .nil))))))) (by decide +kernel)
private theorem row9597 : Covered 9597 9598 :=
  one (certified_pair (j:=9597) (d:=177) p1474099057 p1474099411 (by decide +kernel))
private theorem p8669 : Nat.Prime 8669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p1474406183 : Nat.Prime 1474406183 :=
  certified_prime (a:=5) (f:=[(2, 1), (277, 1), (307, 1), (8669, 1)]) (.cons p2 (.cons p277 (.cons p307 (.cons p8669 .nil)))) (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p73720331 : Nat.Prime 73720331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (61, 1), (7109, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p61 (.cons p7109 .nil))))) (by decide +kernel)
private theorem p1474406621 : Nat.Prime 1474406621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73720331, 1)]) (.cons p2 (.cons p5 (.cons p73720331 .nil))) (by decide +kernel)
private theorem row9598 : Covered 9598 9599 :=
  one (certified_pair (j:=9598) (d:=219) p1474406183 p1474406621 (by decide +kernel))
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p443123 : Nat.Prime 443123 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (13033, 1)]) (.cons p2 (.cons p17 (.cons p13033 .nil))) (by decide +kernel)
private theorem p11521199 : Nat.Prime 11521199 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443123, 1)]) (.cons p2 (.cons p13 (.cons p443123 .nil))) (by decide +kernel)
private theorem p1474713473 : Nat.Prime 1474713473 :=
  certified_prime (a:=3) (f:=[(2, 7), (11521199, 1)]) (.cons p2 (.cons p11521199 .nil)) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p1474713731 : Nat.Prime 1474713731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2693, 1), (7823, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2693 (.cons p7823 .nil))))) (by decide +kernel)
private theorem row9599 : Covered 9599 9600 :=
  one (certified_pair (j:=9599) (d:=129) p1474713473 p1474713731 (by decide +kernel))
private theorem p7541 : Nat.Prime 7541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2458367 : Nat.Prime 2458367 :=
  certified_prime (a:=5) (f:=[(2, 1), (163, 1), (7541, 1)]) (.cons p2 (.cons p163 (.cons p7541 .nil))) (by decide +kernel)
private theorem p1475020201 : Nat.Prime 1475020201 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (2458367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2458367 .nil)))) (by decide +kernel)
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p19423 : Nat.Prime 19423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1475021467 : Nat.Prime 1475021467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4219, 1), (19423, 1)]) (.cons p2 (.cons p3 (.cons p4219 (.cons p19423 .nil)))) (by decide +kernel)
private theorem row9600 : Covered 9600 9601 :=
  one (certified_pair (j:=9600) (d:=633) p1475020201 p1475021467 (by decide +kernel))
private theorem p12107 : Nat.Prime 12107 :=
  certified_prime (a:=2) (f:=[(2, 1), (6053, 1)]) (.cons p2 (.cons p6053 .nil)) (by decide +kernel)
private theorem p96857 : Nat.Prime 96857 :=
  certified_prime (a:=3) (f:=[(2, 3), (12107, 1)]) (.cons p2 (.cons p12107 .nil)) (by decide +kernel)
private theorem p1355999 : Nat.Prime 1355999 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (96857, 1)]) (.cons p2 (.cons p7 (.cons p96857 .nil))) (by decide +kernel)
private theorem p1475326913 : Nat.Prime 1475326913 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (1355999, 1)]) (.cons p2 (.cons p17 (.cons p1355999 .nil))) (by decide +kernel)
private theorem p1475329283 : Nat.Prime 1475329283 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (127, 1), (607, 1), (1367, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p607 (.cons p1367 .nil))))) (by decide +kernel)
private theorem row9601 : Covered 9601 9602 :=
  one (certified_pair (j:=9601) (d:=1185) p1475326913 p1475329283 (by decide +kernel))
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p33537167 : Nat.Prime 33537167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (29, 1), (2341, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 (.cons p2341 .nil))))) (by decide +kernel)
private theorem p1475635349 : Nat.Prime 1475635349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (33537167, 1)]) (.cons p2 (.cons p11 (.cons p33537167 .nil))) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p64709 : Nat.Prime 64709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (2311, 1)]) (.cons p2 (.cons p7 (.cons p2311 .nil))) (by decide +kernel)
private theorem p129419 : Nat.Prime 129419 :=
  certified_prime (a:=2) (f:=[(2, 1), (64709, 1)]) (.cons p2 (.cons p64709 .nil)) (by decide +kernel)
private theorem p1475635439 : Nat.Prime 1475635439 :=
  certified_prime (a:=11) (f:=[(2, 1), (5701, 1), (129419, 1)]) (.cons p2 (.cons p5701 (.cons p129419 .nil))) (by decide +kernel)
private theorem row9602 : Covered 9602 9603 :=
  one (certified_pair (j:=9602) (d:=45) p1475635349 p1475635439 (by decide +kernel))
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p1475942527 : Nat.Prime 1475942527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (2531, 1), (10799, 1)]) (.cons p2 (.cons p3 (.cons p2531 (.cons p10799 .nil)))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p418351 : Nat.Prime 418351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (2789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2789 .nil)))) (by decide +kernel)
private theorem p2510107 : Nat.Prime 2510107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (418351, 1)]) (.cons p2 (.cons p3 (.cons p418351 .nil))) (by decide +kernel)
private theorem p1475942917 : Nat.Prime 1475942917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (2510107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2510107 .nil)))) (by decide +kernel)
private theorem row9603 : Covered 9603 9604 :=
  one (certified_pair (j:=9603) (d:=195) p1475942527 p1475942917 (by decide +kernel))
private theorem p356927 : Nat.Prime 356927 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (997, 1)]) (.cons p2 (.cons p179 (.cons p997 .nil))) (by decide +kernel)
private theorem p1476250073 : Nat.Prime 1476250073 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (356927, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p356927 .nil)))) (by decide +kernel)
private theorem p266953 : Nat.Prime 266953 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 2), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1476250091 : Nat.Prime 1476250091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (79, 1), (266953, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p266953 .nil))))) (by decide +kernel)
private theorem row9604 : Covered 9604 9605 :=
  one (certified_pair (j:=9604) (d:=9) p1476250073 p1476250091 (by decide +kernel))
private theorem p327251 : Nat.Prime 327251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p3927013 : Nat.Prime 3927013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (327251, 1)]) (.cons p2 (.cons p3 (.cons p327251 .nil))) (by decide +kernel)
private theorem p1476556889 : Nat.Prime 1476556889 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (3927013, 1)]) (.cons p2 (.cons p47 (.cons p3927013 .nil))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p733147 : Nat.Prime 733147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p1476558059 : Nat.Prime 1476558059 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (53, 1), (733147, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p733147 .nil)))) (by decide +kernel)
private theorem row9605 : Covered 9605 9606 :=
  one (certified_pair (j:=9605) (d:=585) p1476556889 p1476558059 (by decide +kernel))
private theorem p123072049 : Nat.Prime 123072049 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 4), (11, 1), (89, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p97 .nil))))) (by decide +kernel)
private theorem p1476864589 : Nat.Prime 1476864589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (123072049, 1)]) (.cons p2 (.cons p3 (.cons p123072049 .nil))) (by decide +kernel)
private theorem p19963 : Nat.Prime 19963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p598891 : Nat.Prime 598891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19963 .nil)))) (by decide +kernel)
private theorem p1476865207 : Nat.Prime 1476865207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (137, 1), (598891, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p598891 .nil)))) (by decide +kernel)
private theorem row9606 : Covered 9606 9607 :=
  one (certified_pair (j:=9606) (d:=309) p1476864589 p1476865207 (by decide +kernel))
private theorem p808081 : Nat.Prime 808081 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p1477172069 : Nat.Prime 1477172069 :=
  certified_prime (a:=2) (f:=[(2, 2), (457, 1), (808081, 1)]) (.cons p2 (.cons p457 (.cons p808081 .nil))) (by decide +kernel)
private theorem p9001 : Nat.Prime 9001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2808313 : Nat.Prime 2808313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (9001, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9001 .nil)))) (by decide +kernel)
private theorem p1477172639 : Nat.Prime 1477172639 :=
  certified_prime (a:=13) (f:=[(2, 1), (263, 1), (2808313, 1)]) (.cons p2 (.cons p263 (.cons p2808313 .nil))) (by decide +kernel)
private theorem row9607 : Covered 9607 9608 :=
  one (certified_pair (j:=9607) (d:=285) p1477172069 p1477172639 (by decide +kernel))
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p1477479821 : Nat.Prime 1477479821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (547, 1), (4657, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p547 (.cons p4657 .nil))))) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2046371 : Nat.Prime 2046371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (4759, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p4759 .nil)))) (by decide +kernel)
private theorem p1477479863 : Nat.Prime 1477479863 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (2046371, 1)]) (.cons p2 (.cons p19 (.cons p2046371 .nil))) (by decide +kernel)
private theorem row9608 : Covered 9608 9609 :=
  one (certified_pair (j:=9608) (d:=21) p1477479821 p1477479863 (by decide +kernel))
private theorem p1477787323 : Nat.Prime 1477787323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (653, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p653 (.cons p2017 .nil)))))) (by decide +kernel)
private theorem p22189 : Nat.Prime 22189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 2)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1477787401 : Nat.Prime 1477787401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (37, 1), (22189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p22189 .nil))))) (by decide +kernel)
private theorem row9609 : Covered 9609 9610 :=
  one (certified_pair (j:=9609) (d:=39) p1477787323 p1477787401 (by decide +kernel))
private theorem p184761851 : Nat.Prime 184761851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (13, 1), (5801, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p5801 .nil))))) (by decide +kernel)
private theorem p1478094809 : Nat.Prime 1478094809 :=
  certified_prime (a:=3) (f:=[(2, 3), (184761851, 1)]) (.cons p2 (.cons p184761851 .nil)) (by decide +kernel)
private theorem p487177 : Nat.Prime 487177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p383 .nil)))) (by decide +kernel)
private theorem p1478095019 : Nat.Prime 1478095019 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (41, 1), (487177, 1)]) (.cons p2 (.cons p37 (.cons p41 (.cons p487177 .nil)))) (by decide +kernel)
private theorem row9610 : Covered 9610 9611 :=
  one (certified_pair (j:=9610) (d:=105) p1478094809 p1478095019 (by decide +kernel))
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p1478402459 : Nat.Prime 1478402459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (487, 1), (2203, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p487 (.cons p2203 .nil))))) (by decide +kernel)
private theorem p1093493 : Nat.Prime 1093493 :=
  certified_prime (a:=2) (f:=[(2, 2), (461, 1), (593, 1)]) (.cons p2 (.cons p461 (.cons p593 .nil))) (by decide +kernel)
private theorem p1478402537 : Nat.Prime 1478402537 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (1093493, 1)]) (.cons p2 (.cons p13 (.cons p1093493 .nil))) (by decide +kernel)
private theorem row9611 : Covered 9611 9612 :=
  one (certified_pair (j:=9611) (d:=39) p1478402459 p1478402537 (by decide +kernel))
private theorem p5476699 : Nat.Prime 5476699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p181 .nil)))) (by decide +kernel)
private theorem p1478708731 : Nat.Prime 1478708731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (5476699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5476699 .nil)))) (by decide +kernel)
private theorem p36307 : Nat.Prime 36307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2017, 1)]) (.cons p2 (.cons p3 (.cons p2017 .nil))) (by decide +kernel)
private theorem p1478711497 : Nat.Prime 1478711497 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1697, 1), (36307, 1)]) (.cons p2 (.cons p3 (.cons p1697 (.cons p36307 .nil)))) (by decide +kernel)
private theorem row9612 : Covered 9612 9613 :=
  one (certified_pair (j:=9612) (d:=1383) p1478708731 p1478711497 (by decide +kernel))
private theorem p43541 : Nat.Prime 43541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p87083 : Nat.Prime 87083 :=
  certified_prime (a:=2) (f:=[(2, 1), (43541, 1)]) (.cons p2 (.cons p43541 .nil)) (by decide +kernel)
private theorem p33614039 : Nat.Prime 33614039 :=
  certified_prime (a:=7) (f:=[(2, 1), (193, 1), (87083, 1)]) (.cons p2 (.cons p193 (.cons p87083 .nil))) (by decide +kernel)
private theorem p1479017717 : Nat.Prime 1479017717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (33614039, 1)]) (.cons p2 (.cons p11 (.cons p33614039 .nil))) (by decide +kernel)
private theorem p1479017807 : Nat.Prime 1479017807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (29, 1), (149, 1), (1063, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29 (.cons p149 (.cons p1063 .nil)))))) (by decide +kernel)
private theorem row9613 : Covered 9613 9614 :=
  one (certified_pair (j:=9613) (d:=45) p1479017717 p1479017807 (by decide +kernel))
private theorem p15919 : Nat.Prime 15919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p350219 : Nat.Prime 350219 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (15919, 1)]) (.cons p2 (.cons p11 (.cons p15919 .nil))) (by decide +kernel)
private theorem p92457817 : Nat.Prime 92457817 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (11, 1), (350219, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p350219 .nil)))) (by decide +kernel)
private theorem p1479325073 : Nat.Prime 1479325073 :=
  certified_prime (a:=3) (f:=[(2, 4), (92457817, 1)]) (.cons p2 (.cons p92457817 .nil)) (by decide +kernel)
private theorem p1479325811 : Nat.Prime 1479325811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (179, 1), (487, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p487 (.cons p1697 .nil))))) (by decide +kernel)
private theorem row9614 : Covered 9614 9615 :=
  one (certified_pair (j:=9614) (d:=369) p1479325073 p1479325811 (by decide +kernel))
private theorem p69959 : Nat.Prime 69959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (263, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p263 .nil)))) (by decide +kernel)
private theorem p1479632851 : Nat.Prime 1479632851 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 2), (47, 1), (69959, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p69959 .nil))))) (by decide +kernel)
private theorem p1479633457 : Nat.Prime 1479633457 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (199, 1), (22129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p22129 .nil))))) (by decide +kernel)
private theorem row9615 : Covered 9615 9616 :=
  one (certified_pair (j:=9615) (d:=303) p1479632851 p1479633457 (by decide +kernel))
private theorem p23599 : Nat.Prime 23599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p369985123 : Nat.Prime 369985123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (67, 1), (23599, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p23599 .nil))))) (by decide +kernel)
private theorem p1479940493 : Nat.Prime 1479940493 :=
  certified_prime (a:=2) (f:=[(2, 2), (369985123, 1)]) (.cons p2 (.cons p369985123 .nil)) (by decide +kernel)
private theorem p1479941303 : Nat.Prime 1479941303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (31, 1), (173, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 (.cons p173 (.cons p857 .nil)))))) (by decide +kernel)
private theorem row9616 : Covered 9616 9617 :=
  one (certified_pair (j:=9616) (d:=405) p1479940493 p1479941303 (by decide +kernel))
private theorem p740124293 : Nat.Prime 740124293 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (983, 1), (4591, 1)]) (.cons p2 (.cons p41 (.cons p983 (.cons p4591 .nil)))) (by decide +kernel)
private theorem p1480248587 : Nat.Prime 1480248587 :=
  certified_prime (a:=2) (f:=[(2, 1), (740124293, 1)]) (.cons p2 (.cons p740124293 .nil)) (by decide +kernel)
private theorem p1480248761 : Nat.Prime 1480248761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (1063, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1063 (.cons p1123 .nil))))) (by decide +kernel)
private theorem row9617 : Covered 9617 9618 :=
  one (certified_pair (j:=9617) (d:=87) p1480248587 p1480248761 (by decide +kernel))
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p2597467 : Nat.Prime 2597467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (4463, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p4463 .nil)))) (by decide +kernel)
private theorem p1480556191 : Nat.Prime 1480556191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (2597467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2597467 .nil))))) (by decide +kernel)
private theorem p6854429 : Nat.Prime 6854429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (229, 1), (1069, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p13708859 : Nat.Prime 13708859 :=
  certified_prime (a:=2) (f:=[(2, 1), (6854429, 1)]) (.cons p2 (.cons p6854429 .nil)) (by decide +kernel)
private theorem p1480556773 : Nat.Prime 1480556773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13708859, 1)]) (.cons p2 (.cons p3 (.cons p13708859 .nil))) (by decide +kernel)
private theorem row9618 : Covered 9618 9619 :=
  one (certified_pair (j:=9618) (d:=291) p1480556191 p1480556773 (by decide +kernel))
private theorem p422621 : Nat.Prime 422621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p113 .nil))))) (by decide +kernel)
private theorem p5071453 : Nat.Prime 5071453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (422621, 1)]) (.cons p2 (.cons p3 (.cons p422621 .nil))) (by decide +kernel)
private theorem p1480864277 : Nat.Prime 1480864277 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (5071453, 1)]) (.cons p2 (.cons p73 (.cons p5071453 .nil))) (by decide +kernel)
private theorem p3758539 : Nat.Prime 3758539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (109, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p821 .nil))))) (by decide +kernel)
private theorem p1480864367 : Nat.Prime 1480864367 :=
  certified_prime (a:=5) (f:=[(2, 1), (197, 1), (3758539, 1)]) (.cons p2 (.cons p197 (.cons p3758539 .nil))) (by decide +kernel)
private theorem row9619 : Covered 9619 9620 :=
  one (certified_pair (j:=9619) (d:=45) p1480864277 p1480864367 (by decide +kernel))
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p144167 : Nat.Prime 144167 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6553, 1)]) (.cons p2 (.cons p11 (.cons p6553 .nil))) (by decide +kernel)
private theorem p1481171759 : Nat.Prime 1481171759 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (467, 1), (144167, 1)]) (.cons p2 (.cons p11 (.cons p467 (.cons p144167 .nil)))) (by decide +kernel)
private theorem p390193 : Nat.Prime 390193 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p739 .nil)))) (by decide +kernel)
private theorem p1481172629 : Nat.Prime 1481172629 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1), (390193, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p390193 .nil)))) (by decide +kernel)
private theorem row9620 : Covered 9620 9621 :=
  one (certified_pair (j:=9620) (d:=435) p1481171759 p1481172629 (by decide +kernel))
private theorem p1481479957 : Nat.Prime 1481479957 :=
  certified_prime (a:=26) (f:=[(2, 2), (3, 4), (11, 2), (23, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p31 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p608161 : Nat.Prime 608161 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p181 .nil))))) (by decide +kernel)
private theorem p35273339 : Nat.Prime 35273339 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (608161, 1)]) (.cons p2 (.cons p29 (.cons p608161 .nil))) (by decide +kernel)
private theorem p1481480239 : Nat.Prime 1481480239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (35273339, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p35273339 .nil)))) (by decide +kernel)
private theorem row9621 : Covered 9621 9622 :=
  one (certified_pair (j:=9621) (d:=141) p1481479957 p1481480239 (by decide +kernel))
private theorem p1481785631 : Nat.Prime 1481785631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (149, 1), (227, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p149 (.cons p227 (.cons p337 .nil)))))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p18773 : Nat.Prime 18773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 2)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p1481790437 : Nat.Prime 1481790437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2819, 1), (18773, 1)]) (.cons p2 (.cons p7 (.cons p2819 (.cons p18773 .nil)))) (by decide +kernel)
private theorem row9622 : Covered 9622 9623 :=
  one (certified_pair (j:=9622) (d:=2403) p1481785631 p1481790437 (by decide +kernel))
private theorem p29423 : Nat.Prime 29423 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (313, 1)]) (.cons p2 (.cons p47 (.cons p313 .nil))) (by decide +kernel)
private theorem p1482095357 : Nat.Prime 1482095357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (257, 1), (29423, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p29423 .nil)))) (by decide +kernel)
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p110753 : Nat.Prime 110753 :=
  certified_prime (a:=3) (f:=[(2, 5), (3461, 1)]) (.cons p2 (.cons p3461 .nil)) (by decide +kernel)
private theorem p1482096647 : Nat.Prime 1482096647 :=
  certified_prime (a:=5) (f:=[(2, 1), (6691, 1), (110753, 1)]) (.cons p2 (.cons p6691 (.cons p110753 .nil))) (by decide +kernel)
private theorem row9623 : Covered 9623 9624 :=
  one (certified_pair (j:=9623) (d:=645) p1482095357 p1482096647 (by decide +kernel))
private theorem p551489 : Nat.Prime 551489 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (1231, 1)]) (.cons p2 (.cons p7 (.cons p1231 .nil))) (by decide +kernel)
private theorem p1102979 : Nat.Prime 1102979 :=
  certified_prime (a:=2) (f:=[(2, 1), (551489, 1)]) (.cons p2 (.cons p551489 .nil)) (by decide +kernel)
private theorem p1482403777 : Nat.Prime 1482403777 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (1102979, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1102979 .nil)))) (by decide +kernel)
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p43721 : Nat.Prime 43721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p1093 .nil))) (by decide +kernel)
private theorem p1482404227 : Nat.Prime 1482404227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5651, 1), (43721, 1)]) (.cons p2 (.cons p3 (.cons p5651 (.cons p43721 .nil)))) (by decide +kernel)
private theorem row9624 : Covered 9624 9625 :=
  one (certified_pair (j:=9624) (d:=225) p1482403777 p1482404227 (by decide +kernel))
private theorem p48767 : Nat.Prime 48767 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (659, 1)]) (.cons p2 (.cons p37 (.cons p659 .nil))) (by decide +kernel)
private theorem p1482711869 : Nat.Prime 1482711869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (691, 1), (48767, 1)]) (.cons p2 (.cons p11 (.cons p691 (.cons p48767 .nil)))) (by decide +kernel)
private theorem p923233 : Nat.Prime 923233 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (59, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1482712199 : Nat.Prime 1482712199 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (73, 1), (923233, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p923233 .nil)))) (by decide +kernel)
private theorem row9625 : Covered 9625 9626 :=
  one (certified_pair (j:=9625) (d:=165) p1482711869 p1482712199 (by decide +kernel))
private theorem p22369 : Nat.Prime 22369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p33149 : Nat.Prime 33149 :=
  certified_prime (a:=2) (f:=[(2, 2), (8287, 1)]) (.cons p2 (.cons p8287 .nil)) (by decide +kernel)
private theorem p1483019963 : Nat.Prime 1483019963 :=
  certified_prime (a:=2) (f:=[(2, 1), (22369, 1), (33149, 1)]) (.cons p2 (.cons p22369 (.cons p33149 .nil))) (by decide +kernel)
private theorem p2346551 : Nat.Prime 2346551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (71, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p661 .nil)))) (by decide +kernel)
private theorem p1483020233 : Nat.Prime 1483020233 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (2346551, 1)]) (.cons p2 (.cons p79 (.cons p2346551 .nil))) (by decide +kernel)
private theorem row9626 : Covered 9626 9627 :=
  one (certified_pair (j:=9626) (d:=135) p1483019963 p1483020233 (by decide +kernel))
private theorem p49843 : Nat.Prime 49843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p6180533 : Nat.Prime 6180533 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (49843, 1)]) (.cons p2 (.cons p31 (.cons p49843 .nil))) (by decide +kernel)
private theorem p123610661 : Nat.Prime 123610661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6180533, 1)]) (.cons p2 (.cons p5 (.cons p6180533 .nil))) (by decide +kernel)
private theorem p247221323 : Nat.Prime 247221323 :=
  certified_prime (a:=2) (f:=[(2, 1), (123610661, 1)]) (.cons p2 (.cons p123610661 .nil)) (by decide +kernel)
private theorem p1483327939 : Nat.Prime 1483327939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (247221323, 1)]) (.cons p2 (.cons p3 (.cons p247221323 .nil))) (by decide +kernel)
private theorem p22993 : Nat.Prime 22993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p367889 : Nat.Prime 367889 :=
  certified_prime (a:=3) (f:=[(2, 4), (22993, 1)]) (.cons p2 (.cons p22993 .nil)) (by decide +kernel)
private theorem p1483328449 : Nat.Prime 1483328449 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (7, 1), (367889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367889 .nil)))) (by decide +kernel)
private theorem row9627 : Covered 9627 9628 :=
  one (certified_pair (j:=9627) (d:=255) p1483327939 p1483328449 (by decide +kernel))
private theorem p11317 : Nat.Prime 11317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1483636067 : Nat.Prime 1483636067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (101, 1), (11317, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p101 (.cons p11317 .nil))))) (by decide +kernel)
private theorem p68891 : Nat.Prime 68891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 2)]) (.cons p2 (.cons p5 (.cons p83 .nil))) (by decide +kernel)
private theorem p1483636577 : Nat.Prime 1483636577 :=
  certified_prime (a:=3) (f:=[(2, 5), (673, 1), (68891, 1)]) (.cons p2 (.cons p673 (.cons p68891 .nil))) (by decide +kernel)
private theorem row9628 : Covered 9628 9629 :=
  one (certified_pair (j:=9628) (d:=255) p1483636067 p1483636577 (by decide +kernel))
private theorem p32327 : Nat.Prime 32327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2309, 1)]) (.cons p2 (.cons p7 (.cons p2309 .nil))) (by decide +kernel)
private theorem p258617 : Nat.Prime 258617 :=
  certified_prime (a:=3) (f:=[(2, 3), (32327, 1)]) (.cons p2 (.cons p32327 .nil)) (by decide +kernel)
private theorem p1483944347 : Nat.Prime 1483944347 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (151, 1), (258617, 1)]) (.cons p2 (.cons p19 (.cons p151 (.cons p258617 .nil)))) (by decide +kernel)
private theorem p11867 : Nat.Prime 11867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (349, 1)]) (.cons p2 (.cons p17 (.cons p349 .nil))) (by decide +kernel)
private theorem p1483944617 : Nat.Prime 1483944617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (11, 1), (29, 1), (11867, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p11867 .nil))))) (by decide +kernel)
private theorem row9629 : Covered 9629 9630 :=
  one (certified_pair (j:=9629) (d:=135) p1483944347 p1483944617 (by decide +kernel))
private theorem p25849 : Nat.Prime 25849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p568679 : Nat.Prime 568679 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (25849, 1)]) (.cons p2 (.cons p11 (.cons p25849 .nil))) (by decide +kernel)
private theorem p1484252191 : Nat.Prime 1484252191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (568679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p568679 .nil))))) (by decide +kernel)
private theorem p123687763 : Nat.Prime 123687763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (67, 1), (83, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p83 (.cons p337 .nil)))))) (by decide +kernel)
private theorem p1484253157 : Nat.Prime 1484253157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (123687763, 1)]) (.cons p2 (.cons p3 (.cons p123687763 .nil))) (by decide +kernel)
private theorem row9630 : Covered 9630 9631 :=
  one (certified_pair (j:=9630) (d:=483) p1484252191 p1484253157 (by decide +kernel))
private theorem p322871 : Nat.Prime 322871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (83, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p389 .nil)))) (by decide +kernel)
private theorem p1484560859 : Nat.Prime 1484560859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (19, 1), (322871, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p322871 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p140477 : Nat.Prime 140477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1484560937 : Nat.Prime 1484560937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1321, 1), (140477, 1)]) (.cons p2 (.cons p1321 (.cons p140477 .nil))) (by decide +kernel)
private theorem row9631 : Covered 9631 9632 :=
  one (certified_pair (j:=9631) (d:=39) p1484560859 p1484560937 (by decide +kernel))
private theorem p6628879 : Nat.Prime 6628879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (17, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p83 .nil))))) (by decide +kernel)
private theorem p742434449 : Nat.Prime 742434449 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (6628879, 1)]) (.cons p2 (.cons p7 (.cons p6628879 .nil))) (by decide +kernel)
private theorem p1484868899 : Nat.Prime 1484868899 :=
  certified_prime (a:=2) (f:=[(2, 1), (742434449, 1)]) (.cons p2 (.cons p742434449 .nil)) (by decide +kernel)
private theorem p383489 : Nat.Prime 383489 :=
  certified_prime (a:=3) (f:=[(2, 9), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p1484869409 : Nat.Prime 1484869409 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (383489, 1)]) (.cons p2 (.cons p11 (.cons p383489 .nil))) (by decide +kernel)
private theorem row9632 : Covered 9632 9633 :=
  one (certified_pair (j:=9632) (d:=255) p1484868899 p1484869409 (by decide +kernel))
private theorem p11787121 : Nat.Prime 11787121 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 4), (5, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p1485177247 : Nat.Prime 1485177247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11787121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11787121 .nil)))) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p210127 : Nat.Prime 210127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (5003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5003 .nil)))) (by decide +kernel)
private theorem p1485177637 : Nat.Prime 1485177637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1), (210127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p210127 .nil))))) (by decide +kernel)
private theorem row9633 : Covered 9633 9634 :=
  one (certified_pair (j:=9633) (d:=195) p1485177247 p1485177637 (by decide +kernel))
private theorem p60761 : Nat.Prime 60761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1944353 : Nat.Prime 1944353 :=
  certified_prime (a:=3) (f:=[(2, 5), (60761, 1)]) (.cons p2 (.cons p60761 .nil)) (by decide +kernel)
private theorem p1485485693 : Nat.Prime 1485485693 :=
  certified_prime (a:=2) (f:=[(2, 2), (191, 1), (1944353, 1)]) (.cons p2 (.cons p191 (.cons p1944353 .nil))) (by decide +kernel)
private theorem p911341 : Nat.Prime 911341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (61, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p83 .nil))))) (by decide +kernel)
private theorem p1485485831 : Nat.Prime 1485485831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (163, 1), (911341, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p911341 .nil)))) (by decide +kernel)
private theorem row9634 : Covered 9634 9635 :=
  one (certified_pair (j:=9634) (d:=69) p1485485693 p1485485831 (by decide +kernel))
private theorem p7819969 : Nat.Prime 7819969 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (13, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1485794111 : Nat.Prime 1485794111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (7819969, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p7819969 .nil)))) (by decide +kernel)
private theorem p19273 : Nat.Prime 19273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1485794117 : Nat.Prime 1485794117 :=
  certified_prime (a:=2) (f:=[(2, 2), (19273, 2)]) (.cons p2 (.cons p19273 .nil)) (by decide +kernel)
private theorem row9635 : Covered 9635 9636 :=
  one (certified_pair (j:=9635) (d:=3) p1485794111 p1485794117 (by decide +kernel))
private theorem p8753 : Nat.Prime 8753 :=
  certified_prime (a:=3) (f:=[(2, 4), (547, 1)]) (.cons p2 (.cons p547 .nil)) (by decide +kernel)
private theorem p28297 : Nat.Prime 28297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p1486101847 : Nat.Prime 1486101847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8753, 1), (28297, 1)]) (.cons p2 (.cons p3 (.cons p8753 (.cons p28297 .nil)))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p616129 : Nat.Prime 616129 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (3209, 1)]) (.cons p2 (.cons p3 (.cons p3209 .nil))) (by decide +kernel)
private theorem p1486103149 : Nat.Prime 1486103149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (67, 1), (616129, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p616129 .nil)))) (by decide +kernel)
private theorem row9636 : Covered 9636 9637 :=
  one (certified_pair (j:=9636) (d:=651) p1486101847 p1486103149 (by decide +kernel))
private theorem p5125553 : Nat.Prime 5125553 :=
  certified_prime (a:=3) (f:=[(2, 4), (563, 1), (569, 1)]) (.cons p2 (.cons p563 (.cons p569 .nil))) (by decide +kernel)
private theorem p1486410371 : Nat.Prime 1486410371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (5125553, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p5125553 .nil)))) (by decide +kernel)
private theorem p1366187 : Nat.Prime 1366187 :=
  certified_prime (a:=2) (f:=[(2, 1), (677, 1), (1009, 1)]) (.cons p2 (.cons p677 (.cons p1009 .nil))) (by decide +kernel)
private theorem p1486411457 : Nat.Prime 1486411457 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (1366187, 1)]) (.cons p2 (.cons p17 (.cons p1366187 .nil))) (by decide +kernel)
private theorem row9637 : Covered 9637 9638 :=
  one (certified_pair (j:=9637) (d:=543) p1486410371 p1486411457 (by decide +kernel))
private theorem p2973437 : Nat.Prime 2973437 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (73, 1), (599, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p599 .nil)))) (by decide +kernel)
private theorem p1486718501 : Nat.Prime 1486718501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (2973437, 1)]) (.cons p2 (.cons p5 (.cons p2973437 .nil))) (by decide +kernel)
private theorem p66029 : Nat.Prime 66029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (971, 1)]) (.cons p2 (.cons p17 (.cons p971 .nil))) (by decide +kernel)
private theorem p132059 : Nat.Prime 132059 :=
  certified_prime (a:=2) (f:=[(2, 1), (66029, 1)]) (.cons p2 (.cons p66029 .nil)) (by decide +kernel)
private theorem p1486720223 : Nat.Prime 1486720223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (433, 1), (132059, 1)]) (.cons p2 (.cons p13 (.cons p433 (.cons p132059 .nil)))) (by decide +kernel)
private theorem row9638 : Covered 9638 9639 :=
  one (certified_pair (j:=9638) (d:=861) p1486718501 p1486720223 (by decide +kernel))
private theorem p48787 : Nat.Prime 48787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p173 .nil)))) (by decide +kernel)
private theorem p24783797 : Nat.Prime 24783797 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (48787, 1)]) (.cons p2 (.cons p127 (.cons p48787 .nil))) (by decide +kernel)
private theorem p1487027821 : Nat.Prime 1487027821 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (24783797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24783797 .nil)))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1487027863 : Nat.Prime 1487027863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (4073, 1), (6761, 1)]) (.cons p2 (.cons p3 (.cons p4073 (.cons p6761 .nil)))) (by decide +kernel)
private theorem row9639 : Covered 9639 9640 :=
  one (certified_pair (j:=9639) (d:=21) p1487027821 p1487027863 (by decide +kernel))
private theorem p1514599 : Nat.Prime 1514599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p479 .nil))))) (by decide +kernel)
private theorem p1487336219 : Nat.Prime 1487336219 :=
  certified_prime (a:=2) (f:=[(2, 1), (491, 1), (1514599, 1)]) (.cons p2 (.cons p491 (.cons p1514599 .nil))) (by decide +kernel)
private theorem p16901551 : Nat.Prime 16901551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (23, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p1487336489 : Nat.Prime 1487336489 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (16901551, 1)]) (.cons p2 (.cons p11 (.cons p16901551 .nil))) (by decide +kernel)
private theorem row9640 : Covered 9640 9641 :=
  one (certified_pair (j:=9640) (d:=135) p1487336219 p1487336489 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p39227 : Nat.Prime 39227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1783, 1)]) (.cons p2 (.cons p11 (.cons p1783 .nil))) (by decide +kernel)
private theorem p39148547 : Nat.Prime 39148547 :=
  certified_prime (a:=2) (f:=[(2, 1), (499, 1), (39227, 1)]) (.cons p2 (.cons p499 (.cons p39227 .nil))) (by decide +kernel)
private theorem p1487644787 : Nat.Prime 1487644787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (39148547, 1)]) (.cons p2 (.cons p19 (.cons p39148547 .nil))) (by decide +kernel)
private theorem p14929 : Nat.Prime 14929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p92977813 : Nat.Prime 92977813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1), (14929, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p14929 .nil)))) (by decide +kernel)
private theorem p1487645009 : Nat.Prime 1487645009 :=
  certified_prime (a:=3) (f:=[(2, 4), (92977813, 1)]) (.cons p2 (.cons p92977813 .nil)) (by decide +kernel)
private theorem row9641 : Covered 9641 9642 :=
  one (certified_pair (j:=9641) (d:=111) p1487644787 p1487645009 (by decide +kernel))
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p49391 : Nat.Prime 49391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p449 .nil)))) (by decide +kernel)
private theorem p1487953267 : Nat.Prime 1487953267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5021, 1), (49391, 1)]) (.cons p2 (.cons p3 (.cons p5021 (.cons p49391 .nil)))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p6199807 : Nat.Prime 6199807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (643, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p643 (.cons p1607 .nil)))) (by decide +kernel)
private theorem p1487953681 : Nat.Prime 1487953681 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (6199807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6199807 .nil)))) (by decide +kernel)
private theorem row9642 : Covered 9642 9643 :=
  one (certified_pair (j:=9642) (d:=207) p1487953267 p1487953681 (by decide +kernel))
private theorem p148826203 : Nat.Prime 148826203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (29, 1), (59, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 (.cons p59 (.cons p109 .nil))))))) (by decide +kernel)
private theorem p1488262031 : Nat.Prime 1488262031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (148826203, 1)]) (.cons p2 (.cons p5 (.cons p148826203 .nil))) (by decide +kernel)
private theorem p18341 : Nat.Prime 18341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p53152219 : Nat.Prime 53152219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (18341, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p18341 .nil))))) (by decide +kernel)
private theorem p1488262133 : Nat.Prime 1488262133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53152219, 1)]) (.cons p2 (.cons p7 (.cons p53152219 .nil))) (by decide +kernel)
private theorem row9643 : Covered 9643 9644 :=
  one (certified_pair (j:=9643) (d:=51) p1488262031 p1488262133 (by decide +kernel))
private theorem p10837 : Nat.Prime 10837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p74428517 : Nat.Prime 74428517 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1), (10837, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p10837 .nil)))) (by decide +kernel)
private theorem p1488570341 : Nat.Prime 1488570341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (74428517, 1)]) (.cons p2 (.cons p5 (.cons p74428517 .nil))) (by decide +kernel)
private theorem p16963 : Nat.Prime 16963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p257 .nil)))) (by decide +kernel)
private theorem p1488571103 : Nat.Prime 1488571103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (89, 1), (16963, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p89 (.cons p16963 .nil))))) (by decide +kernel)
private theorem row9644 : Covered 9644 9645 :=
  one (certified_pair (j:=9644) (d:=381) p1488570341 p1488571103 (by decide +kernel))
private theorem p35449489 : Nat.Prime 35449489 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (17, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p1488878539 : Nat.Prime 1488878539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (35449489, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p35449489 .nil)))) (by decide +kernel)
private theorem p32429 : Nat.Prime 32429 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p1488880249 : Nat.Prime 1488880249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1913, 1), (32429, 1)]) (.cons p2 (.cons p3 (.cons p1913 (.cons p32429 .nil)))) (by decide +kernel)
private theorem row9645 : Covered 9645 9646 :=
  one (certified_pair (j:=9645) (d:=855) p1488878539 p1488880249 (by decide +kernel))
private theorem p38153 : Nat.Prime 38153 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p53185283 : Nat.Prime 53185283 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (41, 1), (38153, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p38153 .nil)))) (by decide +kernel)
private theorem p744593963 : Nat.Prime 744593963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (53185283, 1)]) (.cons p2 (.cons p7 (.cons p53185283 .nil))) (by decide +kernel)
private theorem p1489187927 : Nat.Prime 1489187927 :=
  certified_prime (a:=5) (f:=[(2, 1), (744593963, 1)]) (.cons p2 (.cons p744593963 .nil)) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p16186829 : Nat.Prime 16186829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (139, 1), (4159, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p4159 .nil)))) (by decide +kernel)
private theorem p1489188269 : Nat.Prime 1489188269 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (16186829, 1)]) (.cons p2 (.cons p23 (.cons p16186829 .nil))) (by decide +kernel)
private theorem row9646 : Covered 9646 9647 :=
  one (certified_pair (j:=9646) (d:=171) p1489187927 p1489188269 (by decide +kernel))
private theorem p77813 : Nat.Prime 77813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p1489496447 : Nat.Prime 1489496447 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (563, 1), (77813, 1)]) (.cons p2 (.cons p17 (.cons p563 (.cons p77813 .nil)))) (by decide +kernel)
private theorem p493211 : Nat.Prime 493211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1489497221 : Nat.Prime 1489497221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (151, 1), (493211, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p493211 .nil)))) (by decide +kernel)
private theorem row9647 : Covered 9647 9648 :=
  one (certified_pair (j:=9647) (d:=387) p1489496447 p1489497221 (by decide +kernel))
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p24317 : Nat.Prime 24317 :=
  certified_prime (a:=2) (f:=[(2, 2), (6079, 1)]) (.cons p2 (.cons p6079 .nil)) (by decide +kernel)
private theorem p1489805323 : Nat.Prime 1489805323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10211, 1), (24317, 1)]) (.cons p2 (.cons p3 (.cons p10211 (.cons p24317 .nil)))) (by decide +kernel)
private theorem p730297 : Nat.Prime 730297 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 4), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1489805881 : Nat.Prime 1489805881 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (730297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p730297 .nil))))) (by decide +kernel)
private theorem row9648 : Covered 9648 9649 :=
  one (certified_pair (j:=9648) (d:=279) p1489805323 p1489805881 (by decide +kernel))
private theorem p7164011 : Nat.Prime 7164011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (53, 1), (1931, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p1931 .nil))))) (by decide +kernel)
private theorem p14328023 : Nat.Prime 14328023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7164011, 1)]) (.cons p2 (.cons p7164011 .nil)) (by decide +kernel)
private theorem p1490114393 : Nat.Prime 1490114393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (14328023, 1)]) (.cons p2 (.cons p13 (.cons p14328023 .nil))) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4297, 1)]) (.cons p2 (.cons p4297 .nil)) (by decide +kernel)
private theorem p1490114411 : Nat.Prime 1490114411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8669, 1), (17189, 1)]) (.cons p2 (.cons p5 (.cons p8669 (.cons p17189 .nil)))) (by decide +kernel)
private theorem row9649 : Covered 9649 9650 :=
  one (certified_pair (j:=9649) (d:=9) p1490114393 p1490114411 (by decide +kernel))
private theorem p5104189 : Nat.Prime 5104189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (167, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1490423189 : Nat.Prime 1490423189 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (5104189, 1)]) (.cons p2 (.cons p73 (.cons p5104189 .nil))) (by decide +kernel)
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p745211639 : Nat.Prime 745211639 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (997, 1), (16249, 1)]) (.cons p2 (.cons p23 (.cons p997 (.cons p16249 .nil)))) (by decide +kernel)
private theorem p1490423279 : Nat.Prime 1490423279 :=
  certified_prime (a:=7) (f:=[(2, 1), (745211639, 1)]) (.cons p2 (.cons p745211639 .nil)) (by decide +kernel)
private theorem row9650 : Covered 9650 9651 :=
  one (certified_pair (j:=9650) (d:=45) p1490423189 p1490423279 (by decide +kernel))
private theorem p251473 : Nat.Prime 251473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p13076597 : Nat.Prime 13076597 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (251473, 1)]) (.cons p2 (.cons p13 (.cons p251473 .nil))) (by decide +kernel)
private theorem p1490732059 : Nat.Prime 1490732059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (13076597, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p13076597 .nil)))) (by decide +kernel)
private theorem p88861 : Nat.Prime 88861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p1490732137 : Nat.Prime 1490732137 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (233, 1), (88861, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p88861 .nil)))) (by decide +kernel)
private theorem row9651 : Covered 9651 9652 :=
  one (certified_pair (j:=9651) (d:=39) p1490732059 p1490732137 (by decide +kernel))
private theorem p522073 : Nat.Prime 522073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p53251447 : Nat.Prime 53251447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (522073, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p522073 .nil)))) (by decide +kernel)
private theorem p1491040517 : Nat.Prime 1491040517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53251447, 1)]) (.cons p2 (.cons p7 (.cons p53251447 .nil))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p124669 : Nat.Prime 124669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3463, 1)]) (.cons p2 (.cons p3 (.cons p3463 .nil))) (by decide +kernel)
private theorem p6482789 : Nat.Prime 6482789 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (124669, 1)]) (.cons p2 (.cons p13 (.cons p124669 .nil))) (by decide +kernel)
private theorem p1491041471 : Nat.Prime 1491041471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (6482789, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p6482789 .nil)))) (by decide +kernel)
private theorem row9652 : Covered 9652 9653 :=
  one (certified_pair (j:=9652) (d:=477) p1491040517 p1491041471 (by decide +kernel))
private theorem p50153 : Nat.Prime 50153 :=
  certified_prime (a:=3) (f:=[(2, 3), (6269, 1)]) (.cons p2 (.cons p6269 .nil)) (by decide +kernel)
private theorem p53262487 : Nat.Prime 53262487 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (59, 1), (50153, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p50153 .nil)))) (by decide +kernel)
private theorem p1491349637 : Nat.Prime 1491349637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53262487, 1)]) (.cons p2 (.cons p7 (.cons p53262487 .nil))) (by decide +kernel)
private theorem p16931 : Nat.Prime 16931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1693, 1)]) (.cons p2 (.cons p5 (.cons p1693 .nil))) (by decide +kernel)
private theorem p745675103 : Nat.Prime 745675103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (61, 1), (16931, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p16931 .nil)))) (by decide +kernel)
private theorem p1491350207 : Nat.Prime 1491350207 :=
  certified_prime (a:=5) (f:=[(2, 1), (745675103, 1)]) (.cons p2 (.cons p745675103 .nil)) (by decide +kernel)
private theorem row9653 : Covered 9653 9654 :=
  one (certified_pair (j:=9653) (d:=285) p1491349637 p1491350207 (by decide +kernel))
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p1491658711 : Nat.Prime 1491658711 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (467, 1), (6263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p467 (.cons p6263 .nil)))))) (by decide +kernel)
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p1491659053 : Nat.Prime 1491659053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1039, 1), (9203, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1039 (.cons p9203 .nil))))) (by decide +kernel)
private theorem row9654 : Covered 9654 9655 :=
  one (certified_pair (j:=9654) (d:=171) p1491658711 p1491659053 (by decide +kernel))
private theorem p38287 : Nat.Prime 38287 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p1491967817 : Nat.Prime 1491967817 :=
  certified_prime (a:=3) (f:=[(2, 3), (4871, 1), (38287, 1)]) (.cons p2 (.cons p4871 (.cons p38287 .nil))) (by decide +kernel)
private theorem p1491967931 : Nat.Prime 1491967931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (79, 1), (65123, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p79 (.cons p65123 .nil))))) (by decide +kernel)
private theorem row9655 : Covered 9655 9656 :=
  one (certified_pair (j:=9655) (d:=57) p1491967817 p1491967931 (by decide +kernel))
private theorem p67763 : Nat.Prime 67763 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1993, 1)]) (.cons p2 (.cons p17 (.cons p1993 .nil))) (by decide +kernel)
private theorem p1492276787 : Nat.Prime 1492276787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (13, 1), (67763, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p67763 .nil))))) (by decide +kernel)
private theorem p3008623 : Nat.Prime 3008623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (6869, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p6869 .nil)))) (by decide +kernel)
private theorem p1492277009 : Nat.Prime 1492277009 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (3008623, 1)]) (.cons p2 (.cons p31 (.cons p3008623 .nil))) (by decide +kernel)
private theorem row9656 : Covered 9656 9657 :=
  one (certified_pair (j:=9656) (d:=111) p1492276787 p1492277009 (by decide +kernel))
private theorem p1492585711 : Nat.Prime 1492585711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (79, 1), (8179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p79 (.cons p8179 .nil))))))) (by decide +kernel)
private theorem p13831 : Nat.Prime 13831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 .nil)))) (by decide +kernel)
private theorem p1492586197 : Nat.Prime 1492586197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (23, 2), (13831, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p13831 .nil))))) (by decide +kernel)
private theorem row9657 : Covered 9657 9658 :=
  one (certified_pair (j:=9657) (d:=243) p1492585711 p1492586197 (by decide +kernel))
private theorem p12329 : Nat.Prime 12329 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p1492893953 : Nat.Prime 1492893953 :=
  certified_prime (a:=3) (f:=[(2, 8), (11, 1), (43, 1), (12329, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p12329 .nil)))) (by decide +kernel)
private theorem p13571783 : Nat.Prime 13571783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (601, 1), (1613, 1)]) (.cons p2 (.cons p7 (.cons p601 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p1492896131 : Nat.Prime 1492896131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13571783, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13571783 .nil)))) (by decide +kernel)
private theorem row9658 : Covered 9658 9659 :=
  one (certified_pair (j:=9658) (d:=1089) p1492893953 p1492896131 (by decide +kernel))
private theorem p1904597 : Nat.Prime 1904597 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (2417, 1)]) (.cons p2 (.cons p197 (.cons p2417 .nil))) (by decide +kernel)
private theorem p186650507 : Nat.Prime 186650507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1904597, 1)]) (.cons p2 (.cons p7 (.cons p1904597 .nil))) (by decide +kernel)
private theorem p1493204057 : Nat.Prime 1493204057 :=
  certified_prime (a:=3) (f:=[(2, 3), (186650507, 1)]) (.cons p2 (.cons p186650507 .nil)) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p45131 : Nat.Prime 45131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4513, 1)]) (.cons p2 (.cons p5 (.cons p4513 .nil))) (by decide +kernel)
private theorem p1493204267 : Nat.Prime 1493204267 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (233, 1), (45131, 1)]) (.cons p2 (.cons p71 (.cons p233 (.cons p45131 .nil)))) (by decide +kernel)
private theorem row9659 : Covered 9659 9660 :=
  one (certified_pair (j:=9659) (d:=105) p1493204057 p1493204267 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p1493513239 : Nat.Prime 1493513239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 4), (43, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p2411 .nil))))) (by decide +kernel)
private theorem p80713 : Nat.Prime 80713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59 .nil)))) (by decide +kernel)
private theorem p41486483 : Nat.Prime 41486483 :=
  certified_prime (a:=2) (f:=[(2, 1), (257, 1), (80713, 1)]) (.cons p2 (.cons p257 (.cons p80713 .nil))) (by decide +kernel)
private theorem p1493513389 : Nat.Prime 1493513389 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (41486483, 1)]) (.cons p2 (.cons p3 (.cons p41486483 .nil))) (by decide +kernel)
private theorem row9660 : Covered 9660 9661 :=
  one (certified_pair (j:=9660) (d:=75) p1493513239 p1493513389 (by decide +kernel))
private theorem p47441 : Nat.Prime 47441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (593, 1)]) (.cons p2 (.cons p5 (.cons p593 .nil))) (by decide +kernel)
private theorem p23340973 : Nat.Prime 23340973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (47441, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p47441 .nil)))) (by decide +kernel)
private theorem p1493822273 : Nat.Prime 1493822273 :=
  certified_prime (a:=3) (f:=[(2, 6), (23340973, 1)]) (.cons p2 (.cons p23340973 .nil)) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p662743 : Nat.Prime 662743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (4091, 1)]) (.cons p2 (.cons p3 (.cons p4091 .nil))) (by decide +kernel)
private theorem p1493822723 : Nat.Prime 1493822723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (23, 1), (662743, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p662743 .nil)))) (by decide +kernel)
private theorem row9661 : Covered 9661 9662 :=
  one (certified_pair (j:=9661) (d:=225) p1493822273 p1493822723 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p105667 : Nat.Prime 105667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p1494131381 : Nat.Prime 1494131381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (101, 1), (105667, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p105667 .nil))))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p67915093 : Nat.Prime 67915093 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (383, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 (.cons p2111 .nil))))) (by decide +kernel)
private theorem p1494132047 : Nat.Prime 1494132047 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (67915093, 1)]) (.cons p2 (.cons p11 (.cons p67915093 .nil))) (by decide +kernel)
private theorem row9662 : Covered 9662 9663 :=
  one (certified_pair (j:=9662) (d:=333) p1494131381 p1494132047 (by decide +kernel))
private theorem p94849 : Nat.Prime 94849 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p19159499 : Nat.Prime 19159499 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (94849, 1)]) (.cons p2 (.cons p101 (.cons p94849 .nil))) (by decide +kernel)
private theorem p1494440923 : Nat.Prime 1494440923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19159499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19159499 .nil)))) (by decide +kernel)
private theorem p1494441001 : Nat.Prime 1494441001 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 3), (13, 1), (53, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 (.cons p241 .nil)))))) (by decide +kernel)
private theorem row9663 : Covered 9663 9664 :=
  one (certified_pair (j:=9663) (d:=39) p1494440923 p1494441001 (by decide +kernel))
private theorem p149474977 : Nat.Prime 149474977 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (19, 1), (23, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p509 .nil)))))) (by decide +kernel)
private theorem p1494749771 : Nat.Prime 1494749771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (149474977, 1)]) (.cons p2 (.cons p5 (.cons p149474977 .nil))) (by decide +kernel)
private theorem p1494750713 : Nat.Prime 1494750713 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (29, 1), (101, 1), (701, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p101 (.cons p701 .nil)))))) (by decide +kernel)
private theorem row9664 : Covered 9664 9665 :=
  one (certified_pair (j:=9664) (d:=471) p1494749771 p1494750713 (by decide +kernel))
private theorem p67957 : Nat.Prime 67957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p809 .nil)))) (by decide +kernel)
private theorem p271829 : Nat.Prime 271829 :=
  certified_prime (a:=2) (f:=[(2, 2), (67957, 1)]) (.cons p2 (.cons p67957 .nil)) (by decide +kernel)
private theorem p29901191 : Nat.Prime 29901191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (271829, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p271829 .nil)))) (by decide +kernel)
private theorem p1495059551 : Nat.Prime 1495059551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (29901191, 1)]) (.cons p2 (.cons p5 (.cons p29901191 .nil))) (by decide +kernel)
private theorem p1495059557 : Nat.Prime 1495059557 :=
  certified_prime (a:=2) (f:=[(2, 2), (19333, 2)]) (.cons p2 (.cons p19333 .nil)) (by decide +kernel)
private theorem row9665 : Covered 9665 9666 :=
  one (certified_pair (j:=9665) (d:=3) p1495059551 p1495059557 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1495368247 : Nat.Prime 1495368247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (193, 1), (2053, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p193 (.cons p2053 .nil)))))) (by decide +kernel)
private theorem p23561 : Nat.Prime 23561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1495369549 : Nat.Prime 1495369549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (43, 1), (23561, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 (.cons p23561 .nil))))) (by decide +kernel)
private theorem row9666 : Covered 9666 9667 :=
  one (certified_pair (j:=9666) (d:=651) p1495368247 p1495369549 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p74783903 : Nat.Prime 74783903 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (709, 1), (2293, 1)]) (.cons p2 (.cons p23 (.cons p709 (.cons p2293 .nil)))) (by decide +kernel)
private theorem p1495678061 : Nat.Prime 1495678061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (74783903, 1)]) (.cons p2 (.cons p5 (.cons p74783903 .nil))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p79829 : Nat.Prime 79829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2851, 1)]) (.cons p2 (.cons p7 (.cons p2851 .nil))) (by decide +kernel)
private theorem p638633 : Nat.Prime 638633 :=
  certified_prime (a:=3) (f:=[(2, 3), (79829, 1)]) (.cons p2 (.cons p79829 .nil)) (by decide +kernel)
private theorem p1495678487 : Nat.Prime 1495678487 :=
  certified_prime (a:=5) (f:=[(2, 1), (1171, 1), (638633, 1)]) (.cons p2 (.cons p1171 (.cons p638633 .nil))) (by decide +kernel)
private theorem row9667 : Covered 9667 9668 :=
  one (certified_pair (j:=9667) (d:=213) p1495678061 p1495678487 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p105619 : Nat.Prime 105619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p607 .nil)))) (by decide +kernel)
private theorem p1495987517 : Nat.Prime 1495987517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3541, 1), (105619, 1)]) (.cons p2 (.cons p3541 (.cons p105619 .nil))) (by decide +kernel)
private theorem p4178737 : Nat.Prime 4178737 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (17, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p569 .nil)))) (by decide +kernel)
private theorem p1495987847 : Nat.Prime 1495987847 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (4178737, 1)]) (.cons p2 (.cons p179 (.cons p4178737 .nil))) (by decide +kernel)
private theorem row9668 : Covered 9668 9669 :=
  one (certified_pair (j:=9668) (d:=165) p1495987517 p1495987847 (by decide +kernel))
private theorem p38237 : Nat.Prime 38237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (79, 1)]) (.cons p2 (.cons p11 (.cons p79 .nil))) (by decide +kernel)
private theorem p229423 : Nat.Prime 229423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (38237, 1)]) (.cons p2 (.cons p3 (.cons p38237 .nil))) (by decide +kernel)
private theorem p1496296807 : Nat.Prime 1496296807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1087, 1), (229423, 1)]) (.cons p2 (.cons p3 (.cons p1087 (.cons p229423 .nil)))) (by decide +kernel)
private theorem p463537 : Nat.Prime 463537 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1496297437 : Nat.Prime 1496297437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (269, 1), (463537, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p463537 .nil)))) (by decide +kernel)
private theorem row9669 : Covered 9669 9670 :=
  one (certified_pair (j:=9669) (d:=315) p1496296807 p1496297437 (by decide +kernel))
private theorem p12479 : Nat.Prime 12479 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p367 .nil))) (by decide +kernel)
private theorem p1496606471 : Nat.Prime 1496606471 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (67, 1), (179, 1), (12479, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p179 (.cons p12479 .nil))))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p1496606717 : Nat.Prime 1496606717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (887, 1), (1237, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p887 (.cons p1237 .nil))))) (by decide +kernel)
private theorem row9670 : Covered 9670 9671 :=
  one (certified_pair (j:=9670) (d:=123) p1496606471 p1496606717 (by decide +kernel))
private theorem p438721 : Nat.Prime 438721 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p1496916053 : Nat.Prime 1496916053 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1), (438721, 1)]) (.cons p2 (.cons p853 (.cons p438721 .nil))) (by decide +kernel)
private theorem p73951 : Nat.Prime 73951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1496916143 : Nat.Prime 1496916143 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (349, 1), (73951, 1)]) (.cons p2 (.cons p29 (.cons p349 (.cons p73951 .nil)))) (by decide +kernel)
private theorem row9671 : Covered 9671 9672 :=
  one (certified_pair (j:=9671) (d:=45) p1496916053 p1496916143 (by decide +kernel))
private theorem p13187 : Nat.Prime 13187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p19 (.cons p347 .nil))) (by decide +kernel)
private theorem p1497225607 : Nat.Prime 1497225607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (127, 1), (149, 1), (13187, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p149 (.cons p13187 .nil))))) (by decide +kernel)
private theorem p594137 : Nat.Prime 594137 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (3229, 1)]) (.cons p2 (.cons p23 (.cons p3229 .nil))) (by decide +kernel)
private theorem p3564823 : Nat.Prime 3564823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (594137, 1)]) (.cons p2 (.cons p3 (.cons p594137 .nil))) (by decide +kernel)
private theorem p1497225661 : Nat.Prime 1497225661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (3564823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3564823 .nil))))) (by decide +kernel)
private theorem row9672 : Covered 9672 9673 :=
  one (certified_pair (j:=9672) (d:=27) p1497225607 p1497225661 (by decide +kernel))
private theorem p121553 : Nat.Prime 121553 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (107, 1)]) (.cons p2 (.cons p71 (.cons p107 .nil))) (by decide +kernel)
private theorem p1701743 : Nat.Prime 1701743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (121553, 1)]) (.cons p2 (.cons p7 (.cons p121553 .nil))) (by decide +kernel)
private theorem p3403487 : Nat.Prime 3403487 :=
  certified_prime (a:=5) (f:=[(2, 1), (1701743, 1)]) (.cons p2 (.cons p1701743 .nil)) (by decide +kernel)
private theorem p1497534281 : Nat.Prime 1497534281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (3403487, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3403487 .nil)))) (by decide +kernel)
private theorem p9187 : Nat.Prime 9187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p1497536123 : Nat.Prime 1497536123 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (547, 1), (9187, 1)]) (.cons p2 (.cons p149 (.cons p547 (.cons p9187 .nil)))) (by decide +kernel)
private theorem row9673 : Covered 9673 9674 :=
  one (certified_pair (j:=9673) (d:=921) p1497534281 p1497536123 (by decide +kernel))
private theorem p1045981 : Nat.Prime 1045981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p149 .nil))))) (by decide +kernel)
private theorem p1497844793 : Nat.Prime 1497844793 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1), (1045981, 1)]) (.cons p2 (.cons p179 (.cons p1045981 .nil))) (by decide +kernel)
private theorem p1497844811 : Nat.Prime 1497844811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (1091, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1091 (.cons p1783 .nil)))))) (by decide +kernel)
private theorem row9674 : Covered 9674 9675 :=
  one (certified_pair (j:=9674) (d:=9) p1497844793 p1497844811 (by decide +kernel))
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p7343893 : Nat.Prime 7343893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (53, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1283 .nil)))) (by decide +kernel)
private theorem p249692363 : Nat.Prime 249692363 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (7343893, 1)]) (.cons p2 (.cons p17 (.cons p7343893 .nil))) (by decide +kernel)
private theorem p1498154179 : Nat.Prime 1498154179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (249692363, 1)]) (.cons p2 (.cons p3 (.cons p249692363 .nil))) (by decide +kernel)
private theorem p2600963 : Nat.Prime 2600963 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (31, 1), (461, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p461 .nil))))) (by decide +kernel)
private theorem p1498154689 : Nat.Prime 1498154689 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (2600963, 1)]) (.cons p2 (.cons p3 (.cons p2600963 .nil))) (by decide +kernel)
private theorem row9675 : Covered 9675 9676 :=
  one (certified_pair (j:=9675) (d:=255) p1498154179 p1498154689 (by decide +kernel))
private theorem p55829 : Nat.Prime 55829 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (821, 1)]) (.cons p2 (.cons p17 (.cons p821 .nil))) (by decide +kernel)
private theorem p111659 : Nat.Prime 111659 :=
  certified_prime (a:=2) (f:=[(2, 1), (55829, 1)]) (.cons p2 (.cons p55829 .nil)) (by decide +kernel)
private theorem p749231891 : Nat.Prime 749231891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (61, 1), (111659, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 (.cons p111659 .nil))))) (by decide +kernel)
private theorem p1498463783 : Nat.Prime 1498463783 :=
  certified_prime (a:=5) (f:=[(2, 1), (749231891, 1)]) (.cons p2 (.cons p749231891 .nil)) (by decide +kernel)
private theorem p113969 : Nat.Prime 113969 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (419, 1)]) (.cons p2 (.cons p17 (.cons p419 .nil))) (by decide +kernel)
private theorem p1498464413 : Nat.Prime 1498464413 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (173, 1), (113969, 1)]) (.cons p2 (.cons p19 (.cons p173 (.cons p113969 .nil)))) (by decide +kernel)
private theorem row9676 : Covered 9676 9677 :=
  one (certified_pair (j:=9676) (d:=315) p1498463783 p1498464413 (by decide +kernel))
private theorem p1498773539 : Nat.Prime 1498773539 :=
  certified_prime (a:=6) (f:=[(2, 1), (53, 1), (61, 1), (193, 1), (1201, 1)]) (.cons p2 (.cons p53 (.cons p61 (.cons p193 (.cons p1201 .nil))))) (by decide +kernel)
private theorem p42463 : Nat.Prime 42463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1498774049 : Nat.Prime 1498774049 :=
  certified_prime (a:=3) (f:=[(2, 5), (1103, 1), (42463, 1)]) (.cons p2 (.cons p1103 (.cons p42463 .nil))) (by decide +kernel)
private theorem row9677 : Covered 9677 9678 :=
  one (certified_pair (j:=9677) (d:=255) p1498773539 p1498774049 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p30983 : Nat.Prime 30983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2213, 1)]) (.cons p2 (.cons p7 (.cons p2213 .nil))) (by decide +kernel)
private theorem p1735049 : Nat.Prime 1735049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (30983, 1)]) (.cons p2 (.cons p7 (.cons p30983 .nil))) (by decide +kernel)
private theorem p1499082337 : Nat.Prime 1499082337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (1735049, 1)]) (.cons p2 (.cons p3 (.cons p1735049 .nil))) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p43159 : Nat.Prime 43159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7193, 1)]) (.cons p2 (.cons p3 (.cons p7193 .nil))) (by decide +kernel)
private theorem p1499084707 : Nat.Prime 1499084707 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (827, 1), (43159, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p827 (.cons p43159 .nil))))) (by decide +kernel)
private theorem row9678 : Covered 9678 9679 :=
  one (certified_pair (j:=9678) (d:=1185) p1499082337 p1499084707 (by decide +kernel))
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p45853 : Nat.Prime 45853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p3821 .nil))) (by decide +kernel)
private theorem p149939311 : Nat.Prime 149939311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (45853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p45853 .nil))))) (by decide +kernel)
private theorem p1499393111 : Nat.Prime 1499393111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (149939311, 1)]) (.cons p2 (.cons p5 (.cons p149939311 .nil))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p9142643 : Nat.Prime 9142643 :=
  certified_prime (a:=2) (f:=[(2, 1), (1129, 1), (4049, 1)]) (.cons p2 (.cons p1129 (.cons p4049 .nil))) (by decide +kernel)
private theorem p1499393453 : Nat.Prime 1499393453 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (9142643, 1)]) (.cons p2 (.cons p41 (.cons p9142643 .nil))) (by decide +kernel)
private theorem row9679 : Covered 9679 9680 :=
  one (certified_pair (j:=9679) (d:=171) p1499393111 p1499393453 (by decide +kernel))
private theorem p535991 : Nat.Prime 535991 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p1499702819 : Nat.Prime 1499702819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1399, 1), (535991, 1)]) (.cons p2 (.cons p1399 (.cons p535991 .nil))) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p1499703329 : Nat.Prime 1499703329 :=
  certified_prime (a:=3) (f:=[(2, 5), (5639, 1), (8311, 1)]) (.cons p2 (.cons p5639 (.cons p8311 .nil))) (by decide +kernel)
private theorem row9680 : Covered 9680 9681 :=
  one (certified_pair (j:=9680) (d:=255) p1499702819 p1499703329 (by decide +kernel))
private theorem p60887 : Nat.Prime 60887 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (4349, 1)]) (.cons p2 (.cons p7 (.cons p4349 .nil))) (by decide +kernel)
private theorem p250002023 : Nat.Prime 250002023 :=
  certified_prime (a:=5) (f:=[(2, 1), (2053, 1), (60887, 1)]) (.cons p2 (.cons p2053 (.cons p60887 .nil))) (by decide +kernel)
private theorem p1500012139 : Nat.Prime 1500012139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (250002023, 1)]) (.cons p2 (.cons p3 (.cons p250002023 .nil))) (by decide +kernel)
private theorem p1500013657 : Nat.Prime 1500013657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (2357, 1), (8839, 1)]) (.cons p2 (.cons p3 (.cons p2357 (.cons p8839 .nil)))) (by decide +kernel)
private theorem row9681 : Covered 9681 9682 :=
  one (certified_pair (j:=9681) (d:=759) p1500012139 p1500013657 (by decide +kernel))
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p18754027 : Nat.Prime 18754027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (9677, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p9677 .nil))))) (by decide +kernel)
private theorem p187540271 : Nat.Prime 187540271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (18754027, 1)]) (.cons p2 (.cons p5 (.cons p18754027 .nil))) (by decide +kernel)
private theorem p1500322169 : Nat.Prime 1500322169 :=
  certified_prime (a:=3) (f:=[(2, 3), (187540271, 1)]) (.cons p2 (.cons p187540271 .nil)) (by decide +kernel)
private theorem p1500323339 : Nat.Prime 1500323339 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (103, 1), (257, 1), (1667, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p257 (.cons p1667 .nil))))) (by decide +kernel)
private theorem row9682 : Covered 9682 9683 :=
  one (certified_pair (j:=9682) (d:=585) p1500322169 p1500323339 (by decide +kernel))
private theorem p70123 : Nat.Prime 70123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p31 .nil))))) (by decide +kernel)
private theorem p1500632201 : Nat.Prime 1500632201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (107, 1), (70123, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p70123 .nil)))) (by decide +kernel)
private theorem p33713 : Nat.Prime 33713 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p57716657 : Nat.Prime 57716657 :=
  certified_prime (a:=3) (f:=[(2, 4), (107, 1), (33713, 1)]) (.cons p2 (.cons p107 (.cons p33713 .nil))) (by decide +kernel)
private theorem p1500633083 : Nat.Prime 1500633083 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (57716657, 1)]) (.cons p2 (.cons p13 (.cons p57716657 .nil))) (by decide +kernel)
private theorem row9683 : Covered 9683 9684 :=
  one (certified_pair (j:=9683) (d:=441) p1500632201 p1500633083 (by decide +kernel))
private theorem p1500942301 : Nat.Prime 1500942301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (13, 1), (59, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p59 (.cons p593 .nil))))))) (by decide +kernel)
private theorem p77761 : Nat.Prime 77761 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1500942823 : Nat.Prime 1500942823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3217, 1), (77761, 1)]) (.cons p2 (.cons p3 (.cons p3217 (.cons p77761 .nil)))) (by decide +kernel)
private theorem row9684 : Covered 9684 9685 :=
  one (certified_pair (j:=9684) (d:=261) p1500942301 p1500942823 (by decide +kernel))
private theorem p13647749 : Nat.Prime 13647749 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 2), (4057, 1)]) (.cons p2 (.cons p29 (.cons p4057 .nil))) (by decide +kernel)
private theorem p1501252391 : Nat.Prime 1501252391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (13647749, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13647749 .nil)))) (by decide +kernel)
private theorem p671401 : Nat.Prime 671401 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 2), (5, 2), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 .nil)))) (by decide +kernel)
private theorem p1501252637 : Nat.Prime 1501252637 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1), (671401, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p671401 .nil)))) (by decide +kernel)
private theorem row9685 : Covered 9685 9686 :=
  one (certified_pair (j:=9685) (d:=123) p1501252391 p1501252637 (by decide +kernel))
private theorem p1501562207 : Nat.Prime 1501562207 :=
  certified_prime (a:=5) (f:=[(2, 1), (263, 1), (1321, 1), (2161, 1)]) (.cons p2 (.cons p263 (.cons p1321 (.cons p2161 .nil)))) (by decide +kernel)
private theorem p1501562789 : Nat.Prime 1501562789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1), (307, 1), (1249, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p307 (.cons p1249 .nil))))) (by decide +kernel)
private theorem row9686 : Covered 9686 9687 :=
  one (certified_pair (j:=9686) (d:=291) p1501562207 p1501562789 (by decide +kernel))
private theorem p632101 : Nat.Prime 632101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p125155999 : Nat.Prime 125155999 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (11, 1), (632101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p632101 .nil)))) (by decide +kernel)
private theorem p1501871989 : Nat.Prime 1501871989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (125155999, 1)]) (.cons p2 (.cons p3 (.cons p125155999 .nil))) (by decide +kernel)
private theorem p150067 : Nat.Prime 150067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p397 .nil)))) (by decide +kernel)
private theorem p600269 : Nat.Prime 600269 :=
  certified_prime (a:=2) (f:=[(2, 2), (150067, 1)]) (.cons p2 (.cons p150067 .nil)) (by decide +kernel)
private theorem p1501873039 : Nat.Prime 1501873039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1), (600269, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p600269 .nil)))) (by decide +kernel)
private theorem row9687 : Covered 9687 9688 :=
  one (certified_pair (j:=9687) (d:=525) p1501871989 p1501873039 (by decide +kernel))
private theorem p375545473 : Nat.Prime 375545473 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (23, 1), (101, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p101 (.cons p421 .nil))))) (by decide +kernel)
private theorem p1502181893 : Nat.Prime 1502181893 :=
  certified_prime (a:=2) (f:=[(2, 2), (375545473, 1)]) (.cons p2 (.cons p375545473 .nil)) (by decide +kernel)
private theorem p33073 : Nat.Prime 33073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p198439 : Nat.Prime 198439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (33073, 1)]) (.cons p2 (.cons p3 (.cons p33073 .nil))) (by decide +kernel)
private theorem p1502183231 : Nat.Prime 1502183231 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (757, 1), (198439, 1)]) (.cons p2 (.cons p5 (.cons p757 (.cons p198439 .nil)))) (by decide +kernel)
private theorem row9688 : Covered 9688 9689 :=
  one (certified_pair (j:=9688) (d:=669) p1502181893 p1502183231 (by decide +kernel))
private theorem p28894081 : Nat.Prime 28894081 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (101, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p149 .nil))))) (by decide +kernel)
private theorem p1502492213 : Nat.Prime 1502492213 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (28894081, 1)]) (.cons p2 (.cons p13 (.cons p28894081 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p1502493071 : Nat.Prime 1502493071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (1511, 1), (7649, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1511 (.cons p7649 .nil))))) (by decide +kernel)
private theorem row9689 : Covered 9689 9690 :=
  one (certified_pair (j:=9689) (d:=429) p1502492213 p1502493071 (by decide +kernel))
private theorem p22769731 : Nat.Prime 22769731 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (431, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p431 (.cons p587 .nil))))) (by decide +kernel)
private theorem p1502802247 : Nat.Prime 1502802247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (22769731, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p22769731 .nil)))) (by decide +kernel)
private theorem p397567 : Nat.Prime 397567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p1502803261 : Nat.Prime 1502803261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (397567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p397567 .nil))))) (by decide +kernel)
private theorem row9690 : Covered 9690 9691 :=
  one (certified_pair (j:=9690) (d:=507) p1502802247 p1502803261 (by decide +kernel))
private theorem p751556411 : Nat.Prime 751556411 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (269, 1), (2309, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p269 (.cons p2309 .nil))))) (by decide +kernel)
private theorem p1503112823 : Nat.Prime 1503112823 :=
  certified_prime (a:=5) (f:=[(2, 1), (751556411, 1)]) (.cons p2 (.cons p751556411 .nil)) (by decide +kernel)
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p9165323 : Nat.Prime 9165323 :=
  certified_prime (a:=2) (f:=[(2, 1), (643, 1), (7127, 1)]) (.cons p2 (.cons p643 (.cons p7127 .nil))) (by decide +kernel)
private theorem p1503112973 : Nat.Prime 1503112973 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (9165323, 1)]) (.cons p2 (.cons p41 (.cons p9165323 .nil))) (by decide +kernel)
private theorem row9691 : Covered 9691 9692 :=
  one (certified_pair (j:=9691) (d:=75) p1503112823 p1503112973 (by decide +kernel))
private theorem p1503422777 : Nat.Prime 1503422777 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (673, 1), (7547, 1)]) (.cons p2 (.cons p37 (.cons p673 (.cons p7547 .nil)))) (by decide +kernel)
private theorem p1549921 : Nat.Prime 1549921 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3229 .nil)))) (by decide +kernel)
private theorem p1503423371 : Nat.Prime 1503423371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (97, 1), (1549921, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p1549921 .nil)))) (by decide +kernel)
private theorem row9692 : Covered 9692 9693 :=
  one (certified_pair (j:=9692) (d:=297) p1503422777 p1503423371 (by decide +kernel))
private theorem p50124439 : Nat.Prime 50124439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (71, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p71 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p1503733171 : Nat.Prime 1503733171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (50124439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p50124439 .nil)))) (by decide +kernel)
private theorem p34693 : Nat.Prime 34693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1503733393 : Nat.Prime 1503733393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (43, 1), (34693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p34693 .nil))))) (by decide +kernel)
private theorem row9693 : Covered 9693 9694 :=
  one (certified_pair (j:=9693) (d:=111) p1503733171 p1503733393 (by decide +kernel))
private theorem p11743 : Nat.Prime 11743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1504043441 : Nat.Prime 1504043441 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (1601, 1), (11743, 1)]) (.cons p2 (.cons p5 (.cons p1601 (.cons p11743 .nil)))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p376199 : Nat.Prime 376199 :=
  certified_prime (a:=13) (f:=[(2, 1), (79, 1), (2381, 1)]) (.cons p2 (.cons p79 (.cons p2381 .nil))) (by decide +kernel)
private theorem p1504043603 : Nat.Prime 1504043603 :=
  certified_prime (a:=2) (f:=[(2, 1), (1999, 1), (376199, 1)]) (.cons p2 (.cons p1999 (.cons p376199 .nil))) (by decide +kernel)
private theorem row9694 : Covered 9694 9695 :=
  one (certified_pair (j:=9694) (d:=81) p1504043441 p1504043603 (by decide +kernel))
private theorem p15043537 : Nat.Prime 15043537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (97, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p359 .nil)))) (by decide +kernel)
private theorem p1504353701 : Nat.Prime 1504353701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (15043537, 1)]) (.cons p2 (.cons p5 (.cons p15043537 .nil))) (by decide +kernel)
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p1504353887 : Nat.Prime 1504353887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (9619, 1), (11171, 1)]) (.cons p2 (.cons p7 (.cons p9619 (.cons p11171 .nil)))) (by decide +kernel)
private theorem row9695 : Covered 9695 9696 :=
  one (certified_pair (j:=9695) (d:=93) p1504353701 p1504353887 (by decide +kernel))
private theorem p15031 : Nat.Prime 15031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p2585333 : Nat.Prime 2585333 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (15031, 1)]) (.cons p2 (.cons p43 (.cons p15031 .nil))) (by decide +kernel)
private theorem p1504663807 : Nat.Prime 1504663807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (2585333, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p2585333 .nil)))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1504664389 : Nat.Prime 1504664389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (97, 1), (107, 1), (4027, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p107 (.cons p4027 .nil))))) (by decide +kernel)
private theorem row9696 : Covered 9696 9697 :=
  one (certified_pair (j:=9696) (d:=291) p1504663807 p1504664389 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p14173 : Nat.Prime 14173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p1181 .nil))) (by decide +kernel)
private theorem p53093 : Nat.Prime 53093 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1021, 1)]) (.cons p2 (.cons p13 (.cons p1021 .nil))) (by decide +kernel)
private theorem p1504974179 : Nat.Prime 1504974179 :=
  certified_prime (a:=2) (f:=[(2, 1), (14173, 1), (53093, 1)]) (.cons p2 (.cons p14173 (.cons p53093 .nil))) (by decide +kernel)
private theorem p62791 : Nat.Prime 62791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p1504974689 : Nat.Prime 1504974689 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (107, 1), (62791, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p62791 .nil)))) (by decide +kernel)
private theorem row9697 : Covered 9697 9698 :=
  one (certified_pair (j:=9697) (d:=255) p1504974179 p1504974689 (by decide +kernel))
private theorem p158351 : Nat.Prime 158351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (3167, 1)]) (.cons p2 (.cons p5 (.cons p3167 .nil))) (by decide +kernel)
private theorem p1505284607 : Nat.Prime 1505284607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (97, 1), (158351, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p158351 .nil)))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p67429 : Nat.Prime 67429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p1505284997 : Nat.Prime 1505284997 :=
  certified_prime (a:=2) (f:=[(2, 2), (5581, 1), (67429, 1)]) (.cons p2 (.cons p5581 (.cons p67429 .nil))) (by decide +kernel)
private theorem row9698 : Covered 9698 9699 :=
  one (certified_pair (j:=9698) (d:=195) p1505284607 p1505284997 (by decide +kernel))
private theorem p1505595151 : Nat.Prime 1505595151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (293, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p293 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p17923753 : Nat.Prime 17923753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p53 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p1505595253 : Nat.Prime 1505595253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17923753, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17923753 .nil)))) (by decide +kernel)
private theorem row9699 : Covered 9699 9700 :=
  one (certified_pair (j:=9699) (d:=51) p1505595151 p1505595253 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p14479859 : Nat.Prime 14479859 :=
  certified_prime (a:=2) (f:=[(2, 1), (967, 1), (7487, 1)]) (.cons p2 (.cons p967 (.cons p7487 .nil))) (by decide +kernel)
private theorem p1505905337 : Nat.Prime 1505905337 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (14479859, 1)]) (.cons p2 (.cons p13 (.cons p14479859 .nil))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p150590593 : Nat.Prime 150590593 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (37, 1), (3533, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3533 .nil)))) (by decide +kernel)
private theorem p1505905931 : Nat.Prime 1505905931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (150590593, 1)]) (.cons p2 (.cons p5 (.cons p150590593 .nil))) (by decide +kernel)
private theorem row9700 : Covered 9700 9701 :=
  one (certified_pair (j:=9700) (d:=297) p1505905337 p1505905931 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p13103 : Nat.Prime 13103 :=
  certified_prime (a:=5) (f:=[(2, 1), (6551, 1)]) (.cons p2 (.cons p6551 .nil)) (by decide +kernel)
private theorem p14369 : Nat.Prime 14369 :=
  certified_prime (a:=3) (f:=[(2, 5), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p753108029 : Nat.Prime 753108029 :=
  certified_prime (a:=2) (f:=[(2, 2), (13103, 1), (14369, 1)]) (.cons p2 (.cons p13103 (.cons p14369 .nil))) (by decide +kernel)
private theorem p1506216059 : Nat.Prime 1506216059 :=
  certified_prime (a:=2) (f:=[(2, 1), (753108029, 1)]) (.cons p2 (.cons p753108029 .nil)) (by decide +kernel)
private theorem p10601 : Nat.Prime 10601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p63607 : Nat.Prime 63607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10601, 1)]) (.cons p2 (.cons p3 (.cons p10601 .nil))) (by decide +kernel)
private theorem p636071 : Nat.Prime 636071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (63607, 1)]) (.cons p2 (.cons p5 (.cons p63607 .nil))) (by decide +kernel)
private theorem p188277017 : Nat.Prime 188277017 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (636071, 1)]) (.cons p2 (.cons p37 (.cons p636071 .nil))) (by decide +kernel)
private theorem p1506216137 : Nat.Prime 1506216137 :=
  certified_prime (a:=3) (f:=[(2, 3), (188277017, 1)]) (.cons p2 (.cons p188277017 .nil)) (by decide +kernel)
private theorem row9701 : Covered 9701 9702 :=
  one (certified_pair (j:=9701) (d:=39) p1506216059 p1506216137 (by decide +kernel))
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p23357 : Nat.Prime 23357 :=
  certified_prime (a:=2) (f:=[(2, 2), (5839, 1)]) (.cons p2 (.cons p5839 .nil)) (by decide +kernel)
private theorem p1506526501 : Nat.Prime 1506526501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (43, 1), (23357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p23357 .nil))))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p8263 : Nat.Prime 8263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1506526687 : Nat.Prime 1506526687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (1447, 1), (8263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1447 (.cons p8263 .nil))))) (by decide +kernel)
private theorem row9702 : Covered 9702 9703 :=
  one (certified_pair (j:=9702) (d:=93) p1506526501 p1506526687 (by decide +kernel))
private theorem p259531 : Nat.Prime 259531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p211 .nil))))) (by decide +kernel)
private theorem p1506836987 : Nat.Prime 1506836987 :=
  certified_prime (a:=2) (f:=[(2, 1), (2903, 1), (259531, 1)]) (.cons p2 (.cons p2903 (.cons p259531 .nil))) (by decide +kernel)
private theorem p130439 : Nat.Prime 130439 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 2), (11, 3)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p260879 : Nat.Prime 260879 :=
  certified_prime (a:=11) (f:=[(2, 1), (130439, 1)]) (.cons p2 (.cons p130439 .nil)) (by decide +kernel)
private theorem p9913403 : Nat.Prime 9913403 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (260879, 1)]) (.cons p2 (.cons p19 (.cons p260879 .nil))) (by decide +kernel)
private theorem p1506837257 : Nat.Prime 1506837257 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (9913403, 1)]) (.cons p2 (.cons p19 (.cons p9913403 .nil))) (by decide +kernel)
private theorem row9703 : Covered 9703 9704 :=
  one (certified_pair (j:=9703) (d:=135) p1506836987 p1506837257 (by decide +kernel))
private theorem p94291 : Nat.Prime 94291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p449 .nil))))) (by decide +kernel)
private theorem p10183429 : Nat.Prime 10183429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (94291, 1)]) (.cons p2 (.cons p3 (.cons p94291 .nil))) (by decide +kernel)
private theorem p1507147493 : Nat.Prime 1507147493 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (10183429, 1)]) (.cons p2 (.cons p37 (.cons p10183429 .nil))) (by decide +kernel)
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p25119131 : Nat.Prime 25119131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (263, 1), (9551, 1)]) (.cons p2 (.cons p5 (.cons p263 (.cons p9551 .nil)))) (by decide +kernel)
private theorem p150714787 : Nat.Prime 150714787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (25119131, 1)]) (.cons p2 (.cons p3 (.cons p25119131 .nil))) (by decide +kernel)
private theorem p1507147871 : Nat.Prime 1507147871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (150714787, 1)]) (.cons p2 (.cons p5 (.cons p150714787 .nil))) (by decide +kernel)
private theorem row9704 : Covered 9704 9705 :=
  one (certified_pair (j:=9704) (d:=189) p1507147493 p1507147871 (by decide +kernel))
private theorem p1507458031 : Nat.Prime 1507458031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (73, 1), (4073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p73 (.cons p4073 .nil)))))) (by decide +kernel)
private theorem p125621543 : Nat.Prime 125621543 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (127, 1), (5557, 1)]) (.cons p2 (.cons p89 (.cons p127 (.cons p5557 .nil)))) (by decide +kernel)
private theorem p1507458517 : Nat.Prime 1507458517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (125621543, 1)]) (.cons p2 (.cons p3 (.cons p125621543 .nil))) (by decide +kernel)
private theorem row9705 : Covered 9705 9706 :=
  one (certified_pair (j:=9705) (d:=243) p1507458031 p1507458517 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p627191 : Nat.Prime 627191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (3301, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3301 .nil)))) (by decide +kernel)
private theorem p753883583 : Nat.Prime 753883583 :=
  certified_prime (a:=5) (f:=[(2, 1), (601, 1), (627191, 1)]) (.cons p2 (.cons p601 (.cons p627191 .nil))) (by decide +kernel)
private theorem p1507767167 : Nat.Prime 1507767167 :=
  certified_prime (a:=5) (f:=[(2, 1), (753883583, 1)]) (.cons p2 (.cons p753883583 .nil)) (by decide +kernel)
private theorem p62761 : Nat.Prime 62761 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p523 .nil)))) (by decide +kernel)
private theorem p4142227 : Nat.Prime 4142227 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (62761, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p62761 .nil)))) (by decide +kernel)
private theorem p1507770629 : Nat.Prime 1507770629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (4142227, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4142227 .nil)))) (by decide +kernel)
private theorem row9706 : Covered 9706 9707 :=
  one (certified_pair (j:=9706) (d:=1731) p1507767167 p1507770629 (by decide +kernel))
private theorem p31729 : Nat.Prime 31729 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p1508079371 : Nat.Prime 1508079371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (97, 1), (31729, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p31729 .nil))))) (by decide +kernel)
private theorem p169219 : Nat.Prime 169219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p79 .nil))))) (by decide +kernel)
private theorem p188509967 : Nat.Prime 188509967 :=
  certified_prime (a:=5) (f:=[(2, 1), (557, 1), (169219, 1)]) (.cons p2 (.cons p557 (.cons p169219 .nil))) (by decide +kernel)
private theorem p1508079737 : Nat.Prime 1508079737 :=
  certified_prime (a:=3) (f:=[(2, 3), (188509967, 1)]) (.cons p2 (.cons p188509967 .nil)) (by decide +kernel)
private theorem row9707 : Covered 9707 9708 :=
  one (certified_pair (j:=9707) (d:=183) p1508079371 p1508079737 (by decide +kernel))
private theorem p1508389801 : Nat.Prime 1508389801 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 2), (47, 1), (89, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p89 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p52837 : Nat.Prime 52837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p251398447 : Nat.Prime 251398447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1), (52837, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p52837 .nil))))) (by decide +kernel)
private theorem p1508390683 : Nat.Prime 1508390683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (251398447, 1)]) (.cons p2 (.cons p3 (.cons p251398447 .nil))) (by decide +kernel)
private theorem row9708 : Covered 9708 9709 :=
  one (certified_pair (j:=9708) (d:=441) p1508389801 p1508390683 (by decide +kernel))
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p570613 : Nat.Prime 570613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6793 .nil)))) (by decide +kernel)
private theorem p1508700773 : Nat.Prime 1508700773 :=
  certified_prime (a:=2) (f:=[(2, 2), (661, 1), (570613, 1)]) (.cons p2 (.cons p661 (.cons p570613 .nil))) (by decide +kernel)
private theorem p2743093 : Nat.Prime 2743093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p1508701151 : Nat.Prime 1508701151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (2743093, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2743093 .nil)))) (by decide +kernel)
private theorem row9709 : Covered 9709 9710 :=
  one (certified_pair (j:=9709) (d:=189) p1508700773 p1508701151 (by decide +kernel))
private theorem p25150193 : Nat.Prime 25150193 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (67, 1), (809, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p809 .nil)))) (by decide +kernel)
private theorem p150901159 : Nat.Prime 150901159 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (25150193, 1)]) (.cons p2 (.cons p3 (.cons p25150193 .nil))) (by decide +kernel)
private theorem p1509011591 : Nat.Prime 1509011591 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (150901159, 1)]) (.cons p2 (.cons p5 (.cons p150901159 .nil))) (by decide +kernel)
private theorem p14629 : Nat.Prime 14629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1228837 : Nat.Prime 1228837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (14629, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14629 .nil)))) (by decide +kernel)
private theorem p1509011837 : Nat.Prime 1509011837 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (1228837, 1)]) (.cons p2 (.cons p307 (.cons p1228837 .nil))) (by decide +kernel)
private theorem row9710 : Covered 9710 9711 :=
  one (certified_pair (j:=9710) (d:=123) p1509011591 p1509011837 (by decide +kernel))
private theorem p16699 : Nat.Prime 16699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1509322417 : Nat.Prime 1509322417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (269, 1), (16699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 (.cons p16699 .nil))))) (by decide +kernel)
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1509322579 : Nat.Prime 1509322579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (12601, 1), (19963, 1)]) (.cons p2 (.cons p3 (.cons p12601 (.cons p19963 .nil)))) (by decide +kernel)
private theorem row9711 : Covered 9711 9712 :=
  one (certified_pair (j:=9711) (d:=81) p1509322417 p1509322579 (by decide +kernel))
private theorem p491417 : Nat.Prime 491417 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p23588017 : Nat.Prime 23588017 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (491417, 1)]) (.cons p2 (.cons p3 (.cons p491417 .nil))) (by decide +kernel)
private theorem p1509633089 : Nat.Prime 1509633089 :=
  certified_prime (a:=3) (f:=[(2, 6), (23588017, 1)]) (.cons p2 (.cons p23588017 .nil)) (by decide +kernel)
private theorem p107830967 : Nat.Prime 107830967 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (71, 1), (2351, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p71 (.cons p2351 .nil))))) (by decide +kernel)
private theorem p1509633539 : Nat.Prime 1509633539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107830967, 1)]) (.cons p2 (.cons p7 (.cons p107830967 .nil))) (by decide +kernel)
private theorem row9712 : Covered 9712 9713 :=
  one (certified_pair (j:=9712) (d:=225) p1509633089 p1509633539 (by decide +kernel))
private theorem p3199033 : Nat.Prime 3199033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (157, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1509943577 : Nat.Prime 1509943577 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (3199033, 1)]) (.cons p2 (.cons p59 (.cons p3199033 .nil))) (by decide +kernel)
private theorem p129011 : Nat.Prime 129011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p97 .nil))))) (by decide +kernel)
private theorem p754972373 : Nat.Prime 754972373 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (19, 1), (129011, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p129011 .nil))))) (by decide +kernel)
private theorem p1509944747 : Nat.Prime 1509944747 :=
  certified_prime (a:=2) (f:=[(2, 1), (754972373, 1)]) (.cons p2 (.cons p754972373 .nil)) (by decide +kernel)
private theorem row9713 : Covered 9713 9714 :=
  one (certified_pair (j:=9713) (d:=585) p1509943577 p1509944747 (by decide +kernel))
private theorem p83903 : Nat.Prime 83903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p461 .nil)))) (by decide +kernel)
private theorem p5034181 : Nat.Prime 5034181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (83903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83903 .nil)))) (by decide +kernel)
private theorem p1510254301 : Nat.Prime 1510254301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (5034181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5034181 .nil)))) (by decide +kernel)
private theorem p11986157 : Nat.Prime 11986157 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 2), (17, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p149 .nil))))) (by decide +kernel)
private theorem p1510255783 : Nat.Prime 1510255783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11986157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11986157 .nil)))) (by decide +kernel)
private theorem row9714 : Covered 9714 9715 :=
  one (certified_pair (j:=9714) (d:=741) p1510254301 p1510255783 (by decide +kernel))
private theorem p482917 : Nat.Prime 482917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (5749, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5749 .nil)))) (by decide +kernel)
private theorem p1931669 : Nat.Prime 1931669 :=
  certified_prime (a:=2) (f:=[(2, 2), (482917, 1)]) (.cons p2 (.cons p482917 .nil)) (by decide +kernel)
private theorem p1510565159 : Nat.Prime 1510565159 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (23, 1), (1931669, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p1931669 .nil)))) (by decide +kernel)
private theorem p5318897 : Nat.Prime 5318897 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1), (643, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p643 .nil)))) (by decide +kernel)
private theorem p1510566749 : Nat.Prime 1510566749 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (5318897, 1)]) (.cons p2 (.cons p71 (.cons p5318897 .nil))) (by decide +kernel)
private theorem row9715 : Covered 9715 9716 :=
  one (certified_pair (j:=9715) (d:=795) p1510565159 p1510566749 (by decide +kernel))
private theorem p39759917 : Nat.Prime 39759917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (107, 1), (577, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p107 (.cons p577 .nil))))) (by decide +kernel)
private theorem p1510876847 : Nat.Prime 1510876847 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (39759917, 1)]) (.cons p2 (.cons p19 (.cons p39759917 .nil))) (by decide +kernel)
private theorem p53959891 : Nat.Prime 53959891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1181, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1181 (.cons p1523 .nil))))) (by decide +kernel)
private theorem p1510876949 : Nat.Prime 1510876949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53959891, 1)]) (.cons p2 (.cons p7 (.cons p53959891 .nil))) (by decide +kernel)
private theorem row9716 : Covered 9716 9717 :=
  one (certified_pair (j:=9716) (d:=51) p1510876847 p1510876949 (by decide +kernel))
private theorem p45137 : Nat.Prime 45137 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p251864461 : Nat.Prime 251864461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (45137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p45137 .nil))))) (by decide +kernel)
private theorem p1511186767 : Nat.Prime 1511186767 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (251864461, 1)]) (.cons p2 (.cons p3 (.cons p251864461 .nil))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p1511188981 : Nat.Prime 1511188981 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (907, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p907 (.cons p3967 .nil)))))) (by decide +kernel)
private theorem row9717 : Covered 9717 9718 :=
  one (certified_pair (j:=9717) (d:=1107) p1511186767 p1511188981 (by decide +kernel))
private theorem p1511498561 : Nat.Prime 1511498561 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (11, 1), (13, 1), (17, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p17 (.cons p29 (.cons p67 .nil))))))) (by decide +kernel)
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p60869 : Nat.Prime 60869 :=
  certified_prime (a:=2) (f:=[(2, 2), (15217, 1)]) (.cons p2 (.cons p15217 .nil)) (by decide +kernel)
private theorem p7791233 : Nat.Prime 7791233 :=
  certified_prime (a:=3) (f:=[(2, 7), (60869, 1)]) (.cons p2 (.cons p60869 .nil)) (by decide +kernel)
private theorem p1511499203 : Nat.Prime 1511499203 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (7791233, 1)]) (.cons p2 (.cons p97 (.cons p7791233 .nil))) (by decide +kernel)
private theorem row9718 : Covered 9718 9719 :=
  one (certified_pair (j:=9718) (d:=321) p1511498561 p1511499203 (by decide +kernel))
private theorem p1511809601 : Nat.Prime 1511809601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (7, 1), (347, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p347 (.cons p389 .nil))))) (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p1511810243 : Nat.Prime 1511810243 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (1669, 1), (6379, 1)]) (.cons p2 (.cons p71 (.cons p1669 (.cons p6379 .nil)))) (by decide +kernel)
private theorem row9719 : Covered 9719 9720 :=
  one (certified_pair (j:=9719) (d:=321) p1511809601 p1511810243 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p30559 : Nat.Prime 30559 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p463 .nil)))) (by decide +kernel)
private theorem p1512120439 : Nat.Prime 1512120439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2749, 1), (30559, 1)]) (.cons p2 (.cons p3 (.cons p2749 (.cons p30559 .nil)))) (by decide +kernel)
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p18001447 : Nat.Prime 18001447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (271, 1), (11071, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p11071 .nil)))) (by decide +kernel)
private theorem p1512121549 : Nat.Prime 1512121549 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (18001447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p18001447 .nil)))) (by decide +kernel)
private theorem row9720 : Covered 9720 9721 :=
  one (certified_pair (j:=9720) (d:=555) p1512120439 p1512121549 (by decide +kernel))
private theorem p31079 : Nat.Prime 31079 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (379, 1)]) (.cons p2 (.cons p41 (.cons p379 .nil))) (by decide +kernel)
private theorem p435107 : Nat.Prime 435107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31079, 1)]) (.cons p2 (.cons p7 (.cons p31079 .nil))) (by decide +kernel)
private theorem p1512431933 : Nat.Prime 1512431933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (79, 1), (435107, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p435107 .nil)))) (by decide +kernel)
private theorem p3618259 : Nat.Prime 3618259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (31, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p397 .nil))))) (by decide +kernel)
private theorem p1512432263 : Nat.Prime 1512432263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (3618259, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p3618259 .nil)))) (by decide +kernel)
private theorem row9721 : Covered 9721 9722 :=
  one (certified_pair (j:=9721) (d:=165) p1512431933 p1512432263 (by decide +kernel))
private theorem p1512742307 : Nat.Prime 1512742307 :=
  certified_prime (a:=2) (f:=[(2, 1), (463, 1), (571, 1), (2861, 1)]) (.cons p2 (.cons p463 (.cons p571 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p63031 : Nat.Prime 63031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p191 .nil))))) (by decide +kernel)
private theorem p9454651 : Nat.Prime 9454651 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (63031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p63031 .nil)))) (by decide +kernel)
private theorem p1512744161 : Nat.Prime 1512744161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (9454651, 1)]) (.cons p2 (.cons p5 (.cons p9454651 .nil))) (by decide +kernel)
private theorem row9722 : Covered 9722 9723 :=
  one (certified_pair (j:=9722) (d:=927) p1512742307 p1512744161 (by decide +kernel))
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p252175711 : Nat.Prime 252175711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1297, 1), (6481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1297 (.cons p6481 .nil))))) (by decide +kernel)
private theorem p1513054267 : Nat.Prime 1513054267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (252175711, 1)]) (.cons p2 (.cons p3 (.cons p252175711 .nil))) (by decide +kernel)
private theorem p75683 : Nat.Prime 75683 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (479, 1)]) (.cons p2 (.cons p79 (.cons p479 .nil))) (by decide +kernel)
private theorem p1513054537 : Nat.Prime 1513054537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (17, 1), (75683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p75683 .nil))))) (by decide +kernel)
private theorem row9723 : Covered 9723 9724 :=
  one (certified_pair (j:=9723) (d:=135) p1513054267 p1513054537 (by decide +kernel))
private theorem p1513365593 : Nat.Prime 1513365593 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (61, 1), (109, 1), (1237, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p109 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p1469287 : Nat.Prime 1469287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1513365611 : Nat.Prime 1513365611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (1469287, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p1469287 .nil)))) (by decide +kernel)
private theorem row9724 : Covered 9724 9725 :=
  one (certified_pair (j:=9724) (d:=9) p1513365593 p1513365611 (by decide +kernel))
private theorem p17519 : Nat.Prime 17519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (461, 1)]) (.cons p2 (.cons p19 (.cons p461 .nil))) (by decide +kernel)
private theorem p43201 : Nat.Prime 43201 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 3), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1513676639 : Nat.Prime 1513676639 :=
  certified_prime (a:=13) (f:=[(2, 1), (17519, 1), (43201, 1)]) (.cons p2 (.cons p17519 (.cons p43201 .nil))) (by decide +kernel)
private theorem p138311 : Nat.Prime 138311 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (13831, 1)]) (.cons p2 (.cons p5 (.cons p13831 .nil))) (by decide +kernel)
private theorem p1106489 : Nat.Prime 1106489 :=
  certified_prime (a:=3) (f:=[(2, 3), (138311, 1)]) (.cons p2 (.cons p138311 .nil)) (by decide +kernel)
private theorem p19916803 : Nat.Prime 19916803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1106489, 1)]) (.cons p2 (.cons p3 (.cons p1106489 .nil))) (by decide +kernel)
private theorem p1513677029 : Nat.Prime 1513677029 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (19916803, 1)]) (.cons p2 (.cons p19 (.cons p19916803 .nil))) (by decide +kernel)
private theorem row9725 : Covered 9725 9726 :=
  one (certified_pair (j:=9725) (d:=195) p1513676639 p1513677029 (by decide +kernel))
private theorem p12097 : Nat.Prime 12097 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1513987939 : Nat.Prime 1513987939 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (17, 1), (409, 1), (12097, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p409 (.cons p12097 .nil))))) (by decide +kernel)
private theorem p1513988257 : Nat.Prime 1513988257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (89, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p181 .nil))))) (by decide +kernel)
private theorem row9726 : Covered 9726 9727 :=
  one (certified_pair (j:=9726) (d:=159) p1513987939 p1513988257 (by decide +kernel))
private theorem p13109 : Nat.Prime 13109 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (113, 1)]) (.cons p2 (.cons p29 (.cons p113 .nil))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p28879 : Nat.Prime 28879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p4813 .nil))) (by decide +kernel)
private theorem p757149623 : Nat.Prime 757149623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13109, 1), (28879, 1)]) (.cons p2 (.cons p13109 (.cons p28879 .nil))) (by decide +kernel)
private theorem p1514299247 : Nat.Prime 1514299247 :=
  certified_prime (a:=5) (f:=[(2, 1), (757149623, 1)]) (.cons p2 (.cons p757149623 .nil)) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p37097 : Nat.Prime 37097 :=
  certified_prime (a:=3) (f:=[(2, 3), (4637, 1)]) (.cons p2 (.cons p4637 .nil)) (by decide +kernel)
private theorem p1514299541 : Nat.Prime 1514299541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (157, 1), (37097, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p157 (.cons p37097 .nil))))) (by decide +kernel)
private theorem row9727 : Covered 9727 9728 :=
  one (certified_pair (j:=9727) (d:=147) p1514299247 p1514299541 (by decide +kernel))

theorem block9216 : Covered 9216 9728 :=
  (join (join (join (join (join (join (join (join (join row9216 row9217) (join row9218 row9219)) (join (join row9220 row9221) (join row9222 row9223))) (join (join (join row9224 row9225) (join row9226 row9227)) (join (join row9228 row9229) (join row9230 row9231)))) (join (join (join (join row9232 row9233) (join row9234 row9235)) (join (join row9236 row9237) (join row9238 row9239))) (join (join (join row9240 row9241) (join row9242 row9243)) (join (join row9244 row9245) (join row9246 row9247))))) (join (join (join (join (join row9248 row9249) (join row9250 row9251)) (join (join row9252 row9253) (join row9254 row9255))) (join (join (join row9256 row9257) (join row9258 row9259)) (join (join row9260 row9261) (join row9262 row9263)))) (join (join (join (join row9264 row9265) (join row9266 row9267)) (join (join row9268 row9269) (join row9270 row9271))) (join (join (join row9272 row9273) (join row9274 row9275)) (join (join row9276 row9277) (join row9278 row9279)))))) (join (join (join (join (join (join row9280 row9281) (join row9282 row9283)) (join (join row9284 row9285) (join row9286 row9287))) (join (join (join row9288 row9289) (join row9290 row9291)) (join (join row9292 row9293) (join row9294 row9295)))) (join (join (join (join row9296 row9297) (join row9298 row9299)) (join (join row9300 row9301) (join row9302 row9303))) (join (join (join row9304 row9305) (join row9306 row9307)) (join (join row9308 row9309) (join row9310 row9311))))) (join (join (join (join (join row9312 row9313) (join row9314 row9315)) (join (join row9316 row9317) (join row9318 row9319))) (join (join (join row9320 row9321) (join row9322 row9323)) (join (join row9324 row9325) (join row9326 row9327)))) (join (join (join (join row9328 row9329) (join row9330 row9331)) (join (join row9332 row9333) (join row9334 row9335))) (join (join (join row9336 row9337) (join row9338 row9339)) (join (join row9340 row9341) (join row9342 row9343))))))) (join (join (join (join (join (join (join row9344 row9345) (join row9346 row9347)) (join (join row9348 row9349) (join row9350 row9351))) (join (join (join row9352 row9353) (join row9354 row9355)) (join (join row9356 row9357) (join row9358 row9359)))) (join (join (join (join row9360 row9361) (join row9362 row9363)) (join (join row9364 row9365) (join row9366 row9367))) (join (join (join row9368 row9369) (join row9370 row9371)) (join (join row9372 row9373) (join row9374 row9375))))) (join (join (join (join (join row9376 row9377) (join row9378 row9379)) (join (join row9380 row9381) (join row9382 row9383))) (join (join (join row9384 row9385) (join row9386 row9387)) (join (join row9388 row9389) (join row9390 row9391)))) (join (join (join (join row9392 row9393) (join row9394 row9395)) (join (join row9396 row9397) (join row9398 row9399))) (join (join (join row9400 row9401) (join row9402 row9403)) (join (join row9404 row9405) (join row9406 row9407)))))) (join (join (join (join (join (join row9408 row9409) (join row9410 row9411)) (join (join row9412 row9413) (join row9414 row9415))) (join (join (join row9416 row9417) (join row9418 row9419)) (join (join row9420 row9421) (join row9422 row9423)))) (join (join (join (join row9424 row9425) (join row9426 row9427)) (join (join row9428 row9429) (join row9430 row9431))) (join (join (join row9432 row9433) (join row9434 row9435)) (join (join row9436 row9437) (join row9438 row9439))))) (join (join (join (join (join row9440 row9441) (join row9442 row9443)) (join (join row9444 row9445) (join row9446 row9447))) (join (join (join row9448 row9449) (join row9450 row9451)) (join (join row9452 row9453) (join row9454 row9455)))) (join (join (join (join row9456 row9457) (join row9458 row9459)) (join (join row9460 row9461) (join row9462 row9463))) (join (join (join row9464 row9465) (join row9466 row9467)) (join (join row9468 row9469) (join row9470 row9471)))))))) (join (join (join (join (join (join (join (join row9472 row9473) (join row9474 row9475)) (join (join row9476 row9477) (join row9478 row9479))) (join (join (join row9480 row9481) (join row9482 row9483)) (join (join row9484 row9485) (join row9486 row9487)))) (join (join (join (join row9488 row9489) (join row9490 row9491)) (join (join row9492 row9493) (join row9494 row9495))) (join (join (join row9496 row9497) (join row9498 row9499)) (join (join row9500 row9501) (join row9502 row9503))))) (join (join (join (join (join row9504 row9505) (join row9506 row9507)) (join (join row9508 row9509) (join row9510 row9511))) (join (join (join row9512 row9513) (join row9514 row9515)) (join (join row9516 row9517) (join row9518 row9519)))) (join (join (join (join row9520 row9521) (join row9522 row9523)) (join (join row9524 row9525) (join row9526 row9527))) (join (join (join row9528 row9529) (join row9530 row9531)) (join (join row9532 row9533) (join row9534 row9535)))))) (join (join (join (join (join (join row9536 row9537) (join row9538 row9539)) (join (join row9540 row9541) (join row9542 row9543))) (join (join (join row9544 row9545) (join row9546 row9547)) (join (join row9548 row9549) (join row9550 row9551)))) (join (join (join (join row9552 row9553) (join row9554 row9555)) (join (join row9556 row9557) (join row9558 row9559))) (join (join (join row9560 row9561) (join row9562 row9563)) (join (join row9564 row9565) (join row9566 row9567))))) (join (join (join (join (join row9568 row9569) (join row9570 row9571)) (join (join row9572 row9573) (join row9574 row9575))) (join (join (join row9576 row9577) (join row9578 row9579)) (join (join row9580 row9581) (join row9582 row9583)))) (join (join (join (join row9584 row9585) (join row9586 row9587)) (join (join row9588 row9589) (join row9590 row9591))) (join (join (join row9592 row9593) (join row9594 row9595)) (join (join row9596 row9597) (join row9598 row9599))))))) (join (join (join (join (join (join (join row9600 row9601) (join row9602 row9603)) (join (join row9604 row9605) (join row9606 row9607))) (join (join (join row9608 row9609) (join row9610 row9611)) (join (join row9612 row9613) (join row9614 row9615)))) (join (join (join (join row9616 row9617) (join row9618 row9619)) (join (join row9620 row9621) (join row9622 row9623))) (join (join (join row9624 row9625) (join row9626 row9627)) (join (join row9628 row9629) (join row9630 row9631))))) (join (join (join (join (join row9632 row9633) (join row9634 row9635)) (join (join row9636 row9637) (join row9638 row9639))) (join (join (join row9640 row9641) (join row9642 row9643)) (join (join row9644 row9645) (join row9646 row9647)))) (join (join (join (join row9648 row9649) (join row9650 row9651)) (join (join row9652 row9653) (join row9654 row9655))) (join (join (join row9656 row9657) (join row9658 row9659)) (join (join row9660 row9661) (join row9662 row9663)))))) (join (join (join (join (join (join row9664 row9665) (join row9666 row9667)) (join (join row9668 row9669) (join row9670 row9671))) (join (join (join row9672 row9673) (join row9674 row9675)) (join (join row9676 row9677) (join row9678 row9679)))) (join (join (join (join row9680 row9681) (join row9682 row9683)) (join (join row9684 row9685) (join row9686 row9687))) (join (join (join row9688 row9689) (join row9690 row9691)) (join (join row9692 row9693) (join row9694 row9695))))) (join (join (join (join (join row9696 row9697) (join row9698 row9699)) (join (join row9700 row9701) (join row9702 row9703))) (join (join (join row9704 row9705) (join row9706 row9707)) (join (join row9708 row9709) (join row9710 row9711)))) (join (join (join (join row9712 row9713) (join row9714 row9715)) (join (join row9716 row9717) (join row9718 row9719))) (join (join (join row9720 row9721) (join row9722 row9723)) (join (join row9724 row9725) (join row9726 row9727)))))))))

end Erdos470PrimePairs.Finite
