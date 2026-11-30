module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p16825997 : Nat.Prime 16825997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (61, 1), (6269, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p6269 .nil)))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8413403 : Nat.Prime 8413403 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (353, 1), (701, 1)]) (.cons p2 (.cons p17 (.cons p353 (.cons p701 .nil)))) (by decide +kernel)
private theorem p16826807 : Nat.Prime 16826807 :=
  certified_prime (a:=5) (f:=[(2, 1), (8413403, 1)]) (.cons p2 (.cons p8413403 .nil)) (by decide +kernel)
private theorem row1024 : Covered 1024 1025 :=
  one (certified_pair (j:=1024) (d:=405) p16825997 p16826807 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p271919 : Nat.Prime 271919 :=
  certified_prime (a:=7) (f:=[(2, 1), (79, 1), (1721, 1)]) (.cons p2 (.cons p79 (.cons p1721 .nil))) (by decide +kernel)
private theorem p16858979 : Nat.Prime 16858979 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (271919, 1)]) (.cons p2 (.cons p31 (.cons p271919 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p263429 : Nat.Prime 263429 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (5987, 1)]) (.cons p2 (.cons p11 (.cons p5987 .nil))) (by decide +kernel)
private theorem p526859 : Nat.Prime 526859 :=
  certified_prime (a:=2) (f:=[(2, 1), (263429, 1)]) (.cons p2 (.cons p263429 .nil)) (by decide +kernel)
private theorem p16859489 : Nat.Prime 16859489 :=
  certified_prime (a:=3) (f:=[(2, 5), (526859, 1)]) (.cons p2 (.cons p526859 .nil)) (by decide +kernel)
private theorem row1025 : Covered 1025 1026 :=
  one (certified_pair (j:=1025) (d:=255) p16858979 p16859489 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p16892023 : Nat.Prime 16892023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (89, 1), (4519, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p4519 .nil))))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p16892173 : Nat.Prime 16892173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (59, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p241 .nil))))) (by decide +kernel)
private theorem row1026 : Covered 1026 1027 :=
  one (certified_pair (j:=1026) (d:=75) p16892023 p16892173 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p16924529 : Nat.Prime 16924529 :=
  certified_prime (a:=3) (f:=[(2, 4), (127, 1), (8329, 1)]) (.cons p2 (.cons p127 (.cons p8329 .nil))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p769339 : Nat.Prime 769339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (1583, 1)]) (.cons p2 (.cons p3 (.cons p1583 .nil))) (by decide +kernel)
private theorem p16925459 : Nat.Prime 16925459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (769339, 1)]) (.cons p2 (.cons p11 (.cons p769339 .nil))) (by decide +kernel)
private theorem row1027 : Covered 1027 1028 :=
  one (certified_pair (j:=1027) (d:=465) p16924529 p16925459 (by decide +kernel))
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p16957751 : Nat.Prime 16957751 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 3), (29, 1), (2339, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p16958093 : Nat.Prime 16958093 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1), (1951, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p1951 .nil)))) (by decide +kernel)
private theorem row1028 : Covered 1028 1029 :=
  one (certified_pair (j:=1028) (d:=171) p16957751 p16958093 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p217829 : Nat.Prime 217829 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (59, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p71 .nil)))) (by decide +kernel)
private theorem p16990663 : Nat.Prime 16990663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (217829, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p217829 .nil)))) (by decide +kernel)
private theorem p16991101 : Nat.Prime 16991101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 2), (7, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p31 .nil)))))) (by decide +kernel)
private theorem row1029 : Covered 1029 1030 :=
  one (certified_pair (j:=1029) (d:=219) p16990663 p16991101 (by decide +kernel))
private theorem p25951 : Nat.Prime 25951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 .nil)))) (by decide +kernel)
private theorem p8511929 : Nat.Prime 8511929 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (25951, 1)]) (.cons p2 (.cons p41 (.cons p25951 .nil))) (by decide +kernel)
private theorem p17023859 : Nat.Prime 17023859 :=
  certified_prime (a:=2) (f:=[(2, 1), (8511929, 1)]) (.cons p2 (.cons p8511929 .nil)) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p17023889 : Nat.Prime 17023889 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (97, 1), (1567, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p1567 .nil)))) (by decide +kernel)
private theorem row1030 : Covered 1030 1031 :=
  one (certified_pair (j:=1030) (d:=15) p17023859 p17023889 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17056757 : Nat.Prime 17056757 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (29, 1), (71, 1), (109, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p71 (.cons p109 .nil))))) (by decide +kernel)
private theorem p16657 : Nat.Prime 16657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p66629 : Nat.Prime 66629 :=
  certified_prime (a:=2) (f:=[(2, 2), (16657, 1)]) (.cons p2 (.cons p16657 .nil)) (by decide +kernel)
private theorem p2132129 : Nat.Prime 2132129 :=
  certified_prime (a:=3) (f:=[(2, 5), (66629, 1)]) (.cons p2 (.cons p66629 .nil)) (by decide +kernel)
private theorem p4264259 : Nat.Prime 4264259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2132129, 1)]) (.cons p2 (.cons p2132129 .nil)) (by decide +kernel)
private theorem p8528519 : Nat.Prime 8528519 :=
  certified_prime (a:=17) (f:=[(2, 1), (4264259, 1)]) (.cons p2 (.cons p4264259 .nil)) (by decide +kernel)
private theorem p17057039 : Nat.Prime 17057039 :=
  certified_prime (a:=19) (f:=[(2, 1), (8528519, 1)]) (.cons p2 (.cons p8528519 .nil)) (by decide +kernel)
private theorem row1031 : Covered 1031 1032 :=
  one (certified_pair (j:=1031) (d:=141) p17056757 p17057039 (by decide +kernel))
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p17089669 : Nat.Prime 17089669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (113, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p4201 .nil)))) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p17090239 : Nat.Prime 17090239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p8353 .nil))))) (by decide +kernel)
private theorem row1032 : Covered 1032 1033 :=
  one (certified_pair (j:=1032) (d:=285) p17089669 p17090239 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p17122463 : Nat.Prime 17122463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (379, 1), (461, 1)]) (.cons p2 (.cons p7 (.cons p379 (.cons p461 .nil)))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p856181 : Nat.Prime 856181 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 1), (13, 1), (37, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p89 .nil))))) (by decide +kernel)
private theorem p17123621 : Nat.Prime 17123621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (856181, 1)]) (.cons p2 (.cons p5 (.cons p856181 .nil))) (by decide +kernel)
private theorem row1033 : Covered 1033 1034 :=
  one (certified_pair (j:=1033) (d:=579) p17122463 p17123621 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p41641 : Nat.Prime 41641 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p17156093 : Nat.Prime 17156093 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (41641, 1)]) (.cons p2 (.cons p103 (.cons p41641 .nil))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p17156231 : Nat.Prime 17156231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem row1034 : Covered 1034 1035 :=
  one (certified_pair (j:=1034) (d:=69) p17156093 p17156231 (by decide +kernel))
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p75391 : Nat.Prime 75391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p359 .nil))))) (by decide +kernel)
private theorem p17189149 : Nat.Prime 17189149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (75391, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p75391 .nil)))) (by decide +kernel)
private theorem p954971 : Nat.Prime 954971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (37, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p37 (.cons p89 .nil))))) (by decide +kernel)
private theorem p17189479 : Nat.Prime 17189479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (954971, 1)]) (.cons p2 (.cons p3 (.cons p954971 .nil))) (by decide +kernel)
private theorem row1035 : Covered 1035 1036 :=
  one (certified_pair (j:=1035) (d:=165) p17189149 p17189479 (by decide +kernel))
private theorem p782839 : Nat.Prime 782839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (19, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p109 .nil))))) (by decide +kernel)
private theorem p17222459 : Nat.Prime 17222459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (782839, 1)]) (.cons p2 (.cons p11 (.cons p782839 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p2152817 : Nat.Prime 2152817 :=
  certified_prime (a:=3) (f:=[(2, 4), (197, 1), (683, 1)]) (.cons p2 (.cons p197 (.cons p683 .nil))) (by decide +kernel)
private theorem p17222537 : Nat.Prime 17222537 :=
  certified_prime (a:=3) (f:=[(2, 3), (2152817, 1)]) (.cons p2 (.cons p2152817 .nil)) (by decide +kernel)
private theorem row1036 : Covered 1036 1037 :=
  one (certified_pair (j:=1036) (d:=39) p17222459 p17222537 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p55663 : Nat.Prime 55663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p9277 .nil))) (by decide +kernel)
private theorem p17255531 : Nat.Prime 17255531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (55663, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p55663 .nil)))) (by decide +kernel)
private theorem p308141 : Nat.Prime 308141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p71 .nil))))) (by decide +kernel)
private theorem p17255897 : Nat.Prime 17255897 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (308141, 1)]) (.cons p2 (.cons p7 (.cons p308141 .nil))) (by decide +kernel)
private theorem row1037 : Covered 1037 1038 :=
  one (certified_pair (j:=1037) (d:=183) p17255531 p17255897 (by decide +kernel))
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p17288857 : Nat.Prime 17288857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (47, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p131 .nil))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p17289067 : Nat.Prime 17289067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (149, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p149 (.cons p233 .nil))))) (by decide +kernel)
private theorem row1038 : Covered 1038 1039 :=
  one (certified_pair (j:=1038) (d:=105) p17288857 p17289067 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p17322161 : Nat.Prime 17322161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (293, 1), (739, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p739 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8661161 : Nat.Prime 8661161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (47, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p47 (.cons p271 .nil))))) (by decide +kernel)
private theorem p17322323 : Nat.Prime 17322323 :=
  certified_prime (a:=2) (f:=[(2, 1), (8661161, 1)]) (.cons p2 (.cons p8661161 .nil)) (by decide +kernel)
private theorem row1039 : Covered 1039 1040 :=
  one (certified_pair (j:=1039) (d:=81) p17322161 p17322323 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p10067 : Nat.Prime 10067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p17355509 : Nat.Prime 17355509 :=
  certified_prime (a:=2) (f:=[(2, 2), (431, 1), (10067, 1)]) (.cons p2 (.cons p431 (.cons p10067 .nil))) (by decide +kernel)
private theorem p17355599 : Nat.Prime 17355599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (31, 1), (61, 1), (353, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p61 (.cons p353 .nil))))) (by decide +kernel)
private theorem row1040 : Covered 1040 1041 :=
  one (certified_pair (j:=1040) (d:=45) p17355509 p17355599 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p32563 : Nat.Prime 32563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p17388643 : Nat.Prime 17388643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (32563, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p32563 .nil)))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p17389153 : Nat.Prime 17389153 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 2), (499, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p499 .nil)))) (by decide +kernel)
private theorem row1041 : Covered 1041 1042 :=
  one (certified_pair (j:=1041) (d:=255) p17388643 p17389153 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p174221 : Nat.Prime 174221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p281 .nil)))) (by decide +kernel)
private theorem p348443 : Nat.Prime 348443 :=
  certified_prime (a:=2) (f:=[(2, 1), (174221, 1)]) (.cons p2 (.cons p174221 .nil)) (by decide +kernel)
private theorem p17422151 : Nat.Prime 17422151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (348443, 1)]) (.cons p2 (.cons p5 (.cons p348443 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p101293 : Nat.Prime 101293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p367 .nil)))) (by decide +kernel)
private theorem p17422397 : Nat.Prime 17422397 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (101293, 1)]) (.cons p2 (.cons p43 (.cons p101293 .nil))) (by decide +kernel)
private theorem row1042 : Covered 1042 1043 :=
  one (certified_pair (j:=1042) (d:=123) p17422151 p17422397 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p396719 : Nat.Prime 396719 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (43, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p659 .nil)))) (by decide +kernel)
private theorem p17455637 : Nat.Prime 17455637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (396719, 1)]) (.cons p2 (.cons p11 (.cons p396719 .nil))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p17455727 : Nat.Prime 17455727 :=
  certified_prime (a:=5) (f:=[(2, 1), (1709, 1), (5107, 1)]) (.cons p2 (.cons p1709 (.cons p5107 .nil))) (by decide +kernel)
private theorem row1043 : Covered 1043 1044 :=
  one (certified_pair (j:=1043) (d:=45) p17455637 p17455727 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p17488921 : Nat.Prime 17488921 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (8573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p8573 .nil))))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p17489323 : Nat.Prime 17489323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (149, 1), (6521, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p6521 .nil)))) (by decide +kernel)
private theorem row1044 : Covered 1044 1045 :=
  one (certified_pair (j:=1044) (d:=201) p17488921 p17489323 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p17522327 : Nat.Prime 17522327 :=
  certified_prime (a:=5) (f:=[(2, 1), (853, 1), (10271, 1)]) (.cons p2 (.cons p853 (.cons p10271 .nil))) (by decide +kernel)
private theorem p17522861 : Nat.Prime 17522861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (61, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p61 (.cons p271 .nil))))) (by decide +kernel)
private theorem row1045 : Covered 1045 1046 :=
  one (certified_pair (j:=1045) (d:=267) p17522327 p17522861 (by decide +kernel))
private theorem p96461 : Nat.Prime 96461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p17555903 : Nat.Prime 17555903 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (13, 1), (96461, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p96461 .nil)))) (by decide +kernel)
private theorem p10891 : Nat.Prime 10891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p17556293 : Nat.Prime 17556293 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (31, 1), (10891, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p10891 .nil)))) (by decide +kernel)
private theorem row1046 : Covered 1046 1047 :=
  one (certified_pair (j:=1046) (d:=195) p17555903 p17556293 (by decide +kernel))
private theorem p75169 : Nat.Prime 75169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p17589547 : Nat.Prime 17589547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (75169, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p75169 .nil)))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p146581 : Nat.Prime 146581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p349 .nil))))) (by decide +kernel)
private theorem p17589721 : Nat.Prime 17589721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (146581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p146581 .nil)))) (by decide +kernel)
private theorem row1047 : Covered 1047 1048 :=
  one (certified_pair (j:=1047) (d:=87) p17589547 p17589721 (by decide +kernel))
private theorem p440579 : Nat.Prime 440579 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p109 .nil)))) (by decide +kernel)
private theorem p881159 : Nat.Prime 881159 :=
  certified_prime (a:=11) (f:=[(2, 1), (440579, 1)]) (.cons p2 (.cons p440579 .nil)) (by decide +kernel)
private theorem p17623181 : Nat.Prime 17623181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (881159, 1)]) (.cons p2 (.cons p5 (.cons p881159 .nil))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p17623223 : Nat.Prime 17623223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (73, 1), (6353, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p6353 .nil)))) (by decide +kernel)
private theorem row1048 : Covered 1048 1049 :=
  one (certified_pair (j:=1048) (d:=21) p17623181 p17623223 (by decide +kernel))
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1261199 : Nat.Prime 1261199 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (13417, 1)]) (.cons p2 (.cons p47 (.cons p13417 .nil))) (by decide +kernel)
private theorem p17656787 : Nat.Prime 17656787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1261199, 1)]) (.cons p2 (.cons p7 (.cons p1261199 .nil))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p17656817 : Nat.Prime 17656817 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (79, 1), (229, 1)]) (.cons p2 (.cons p61 (.cons p79 (.cons p229 .nil)))) (by decide +kernel)
private theorem row1049 : Covered 1049 1050 :=
  one (certified_pair (j:=1049) (d:=15) p17656787 p17656817 (by decide +kernel))
private theorem p18313 : Nat.Prime 18313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p17690359 : Nat.Prime 17690359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (18313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p18313 .nil))))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p14891 : Nat.Prime 14891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1489, 1)]) (.cons p2 (.cons p5 (.cons p1489 .nil))) (by decide +kernel)
private theorem p17690509 : Nat.Prime 17690509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (14891, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14891 .nil)))) (by decide +kernel)
private theorem row1050 : Covered 1050 1051 :=
  one (certified_pair (j:=1050) (d:=75) p17690359 p17690509 (by decide +kernel))
private theorem p17723963 : Nat.Prime 17723963 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (73, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p73 (.cons p193 .nil))))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p39563 : Nat.Prime 39563 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (151, 1)]) (.cons p2 (.cons p131 (.cons p151 .nil))) (by decide +kernel)
private theorem p2215529 : Nat.Prime 2215529 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (39563, 1)]) (.cons p2 (.cons p7 (.cons p39563 .nil))) (by decide +kernel)
private theorem p17724233 : Nat.Prime 17724233 :=
  certified_prime (a:=3) (f:=[(2, 3), (2215529, 1)]) (.cons p2 (.cons p2215529 .nil)) (by decide +kernel)
private theorem row1051 : Covered 1051 1052 :=
  one (certified_pair (j:=1051) (d:=135) p17723963 p17724233 (by decide +kernel))
private theorem p17757689 : Nat.Prime 17757689 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (2339, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p170749 : Nat.Prime 170749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8878949 : Nat.Prime 8878949 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (170749, 1)]) (.cons p2 (.cons p13 (.cons p170749 .nil))) (by decide +kernel)
private theorem p17757899 : Nat.Prime 17757899 :=
  certified_prime (a:=2) (f:=[(2, 1), (8878949, 1)]) (.cons p2 (.cons p8878949 .nil)) (by decide +kernel)
private theorem row1052 : Covered 1052 1053 :=
  one (certified_pair (j:=1052) (d:=105) p17757689 p17757899 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p17791447 : Nat.Prime 17791447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (887, 1), (3343, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p3343 .nil)))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p17791597 : Nat.Prime 17791597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (257, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p641 .nil)))) (by decide +kernel)
private theorem row1053 : Covered 1053 1054 :=
  one (certified_pair (j:=1053) (d:=75) p17791447 p17791597 (by decide +kernel))
private theorem p356501 : Nat.Prime 356501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (23, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p17825051 : Nat.Prime 17825051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (356501, 1)]) (.cons p2 (.cons p5 (.cons p356501 .nil))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2228189 : Nat.Prime 2228189 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1), (2011, 1)]) (.cons p2 (.cons p277 (.cons p2011 .nil))) (by decide +kernel)
private theorem p17825513 : Nat.Prime 17825513 :=
  certified_prime (a:=3) (f:=[(2, 3), (2228189, 1)]) (.cons p2 (.cons p2228189 .nil)) (by decide +kernel)
private theorem row1054 : Covered 1054 1055 :=
  one (certified_pair (j:=1054) (d:=231) p17825051 p17825513 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p61583 : Nat.Prime 61583 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (751, 1)]) (.cons p2 (.cons p41 (.cons p751 .nil))) (by decide +kernel)
private theorem p17859071 : Nat.Prime 17859071 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (61583, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p61583 .nil)))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p17859077 : Nat.Prime 17859077 :=
  certified_prime (a:=2) (f:=[(2, 2), (2113, 2)]) (.cons p2 (.cons p2113 .nil)) (by decide +kernel)
private theorem row1055 : Covered 1055 1056 :=
  one (certified_pair (j:=1055) (d:=3) p17859071 p17859077 (by decide +kernel))
private theorem p16033 : Nat.Prime 16033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p17892829 : Nat.Prime 17892829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (31, 1), (16033, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p16033 .nil)))) (by decide +kernel)
private theorem p32771 : Nat.Prime 32771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p113 .nil)))) (by decide +kernel)
private theorem p17892967 : Nat.Prime 17892967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (32771, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p32771 .nil))))) (by decide +kernel)
private theorem row1056 : Covered 1056 1057 :=
  one (certified_pair (j:=1056) (d:=69) p17892829 p17892967 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p40013 : Nat.Prime 40013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1429, 1)]) (.cons p2 (.cons p7 (.cons p1429 .nil))) (by decide +kernel)
private theorem p1280417 : Nat.Prime 1280417 :=
  certified_prime (a:=3) (f:=[(2, 5), (40013, 1)]) (.cons p2 (.cons p40013 .nil)) (by decide +kernel)
private theorem p17925839 : Nat.Prime 17925839 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 1), (1280417, 1)]) (.cons p2 (.cons p7 (.cons p1280417 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p17927669 : Nat.Prime 17927669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (83, 1), (4909, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p4909 .nil)))) (by decide +kernel)
private theorem row1057 : Covered 1057 1058 :=
  one (certified_pair (j:=1057) (d:=915) p17925839 p17927669 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p449011 : Nat.Prime 449011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p17960441 : Nat.Prime 17960441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (449011, 1)]) (.cons p2 (.cons p5 (.cons p449011 .nil))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p17960843 : Nat.Prime 17960843 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (43, 1), (6737, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p6737 .nil)))) (by decide +kernel)
private theorem row1058 : Covered 1058 1059 :=
  one (certified_pair (j:=1058) (d:=201) p17960441 p17960843 (by decide +kernel))
private theorem p176413 : Nat.Prime 176413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (61, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p241 .nil)))) (by decide +kernel)
private theorem p17994127 : Nat.Prime 17994127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (176413, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p176413 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p17994997 : Nat.Prime 17994997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (313, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p1597 .nil)))) (by decide +kernel)
private theorem row1059 : Covered 1059 1060 :=
  one (certified_pair (j:=1059) (d:=435) p17994127 p17994997 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1126781 : Nat.Prime 1126781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (53, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p9014249 : Nat.Prime 9014249 :=
  certified_prime (a:=3) (f:=[(2, 3), (1126781, 1)]) (.cons p2 (.cons p1126781 .nil)) (by decide +kernel)
private theorem p18028499 : Nat.Prime 18028499 :=
  certified_prime (a:=2) (f:=[(2, 1), (9014249, 1)]) (.cons p2 (.cons p9014249 .nil)) (by decide +kernel)
private theorem p160969 : Nat.Prime 160969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p353 .nil)))) (by decide +kernel)
private theorem p18028529 : Nat.Prime 18028529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (160969, 1)]) (.cons p2 (.cons p7 (.cons p160969 .nil))) (by decide +kernel)
private theorem row1060 : Covered 1060 1061 :=
  one (certified_pair (j:=1060) (d:=15) p18028499 p18028529 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1290173 : Nat.Prime 1290173 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1), (577, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p577 .nil)))) (by decide +kernel)
private theorem p18062423 : Nat.Prime 18062423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1290173, 1)]) (.cons p2 (.cons p7 (.cons p1290173 .nil))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p25657 : Nat.Prime 25657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p410513 : Nat.Prime 410513 :=
  certified_prime (a:=3) (f:=[(2, 4), (25657, 1)]) (.cons p2 (.cons p25657 .nil)) (by decide +kernel)
private theorem p18062573 : Nat.Prime 18062573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (410513, 1)]) (.cons p2 (.cons p11 (.cons p410513 .nil))) (by decide +kernel)
private theorem row1061 : Covered 1061 1062 :=
  one (certified_pair (j:=1061) (d:=75) p18062423 p18062573 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p18096487 : Nat.Prime 18096487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (15791, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p15791 .nil)))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p18096541 : Nat.Prime 18096541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p3917 .nil)))))) (by decide +kernel)
private theorem row1062 : Covered 1062 1063 :=
  one (certified_pair (j:=1062) (d:=27) p18096487 p18096541 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4532599 : Nat.Prime 4532599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 2), (571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p571 .nil)))) (by decide +kernel)
private theorem p18130397 : Nat.Prime 18130397 :=
  certified_prime (a:=2) (f:=[(2, 2), (4532599, 1)]) (.cons p2 (.cons p4532599 .nil)) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p50929 : Nat.Prime 50929 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p9065363 : Nat.Prime 9065363 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (50929, 1)]) (.cons p2 (.cons p89 (.cons p50929 .nil))) (by decide +kernel)
private theorem p18130727 : Nat.Prime 18130727 :=
  certified_prime (a:=5) (f:=[(2, 1), (9065363, 1)]) (.cons p2 (.cons p9065363 .nil)) (by decide +kernel)
private theorem row1063 : Covered 1063 1064 :=
  one (certified_pair (j:=1063) (d:=165) p18130397 p18130727 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p18164561 : Nat.Prime 18164561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (4831, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p4831 .nil)))) (by decide +kernel)
private theorem p18164723 : Nat.Prime 18164723 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (41, 1), (89, 1), (131, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p89 (.cons p131 .nil))))) (by decide +kernel)
private theorem row1064 : Covered 1064 1065 :=
  one (certified_pair (j:=1064) (d:=81) p18164561 p18164723 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p46663 : Nat.Prime 46663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p101 .nil))))) (by decide +kernel)
private theorem p18198571 : Nat.Prime 18198571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (46663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p46663 .nil))))) (by decide +kernel)
private theorem p36109 : Nat.Prime 36109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p18198937 : Nat.Prime 18198937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (36109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p36109 .nil)))) (by decide +kernel)
private theorem row1065 : Covered 1065 1066 :=
  one (certified_pair (j:=1065) (d:=183) p18198571 p18198937 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p20719 : Nat.Prime 20719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p207191 : Nat.Prime 207191 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (20719, 1)]) (.cons p2 (.cons p5 (.cons p20719 .nil))) (by decide +kernel)
private theorem p414383 : Nat.Prime 414383 :=
  certified_prime (a:=5) (f:=[(2, 1), (207191, 1)]) (.cons p2 (.cons p207191 .nil)) (by decide +kernel)
private theorem p18232853 : Nat.Prime 18232853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (414383, 1)]) (.cons p2 (.cons p11 (.cons p414383 .nil))) (by decide +kernel)
private theorem p18232943 : Nat.Prime 18232943 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p71 (.cons p83 .nil)))))) (by decide +kernel)
private theorem row1066 : Covered 1066 1067 :=
  one (certified_pair (j:=1066) (d:=45) p18232853 p18232943 (by decide +kernel))
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p149729 : Nat.Prime 149729 :=
  certified_prime (a:=3) (f:=[(2, 5), (4679, 1)]) (.cons p2 (.cons p4679 .nil)) (by decide +kernel)
private theorem p18266939 : Nat.Prime 18266939 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (149729, 1)]) (.cons p2 (.cons p61 (.cons p149729 .nil))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p18267209 : Nat.Prime 18267209 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (47, 1), (2557, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p2557 .nil)))) (by decide +kernel)
private theorem row1067 : Covered 1067 1068 :=
  one (certified_pair (j:=1067) (d:=135) p18266939 p18267209 (by decide +kernel))
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p18301207 : Nat.Prime 18301207 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (5659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p5659 .nil))))) (by decide +kernel)
private theorem p169457 : Nat.Prime 169457 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p18301357 : Nat.Prime 18301357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (169457, 1)]) (.cons p2 (.cons p3 (.cons p169457 .nil))) (by decide +kernel)
private theorem row1068 : Covered 1068 1069 :=
  one (certified_pair (j:=1068) (d:=75) p18301207 p18301357 (by decide +kernel))
private theorem p1309673 : Nat.Prime 1309673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (13, 1), (257, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p18335423 : Nat.Prime 18335423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1309673, 1)]) (.cons p2 (.cons p7 (.cons p1309673 .nil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p916781 : Nat.Prime 916781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (1993, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p18335621 : Nat.Prime 18335621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (916781, 1)]) (.cons p2 (.cons p5 (.cons p916781 .nil))) (by decide +kernel)
private theorem row1069 : Covered 1069 1070 :=
  one (certified_pair (j:=1069) (d:=99) p18335423 p18335621 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p48341 : Nat.Prime 48341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2417, 1)]) (.cons p2 (.cons p5 (.cons p2417 .nil))) (by decide +kernel)
private theorem p18369581 : Nat.Prime 18369581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (48341, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p48341 .nil)))) (by decide +kernel)
private theorem p33893 : Nat.Prime 33893 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (229, 1)]) (.cons p2 (.cons p37 (.cons p229 .nil))) (by decide +kernel)
private theorem p18370007 : Nat.Prime 18370007 :=
  certified_prime (a:=5) (f:=[(2, 1), (271, 1), (33893, 1)]) (.cons p2 (.cons p271 (.cons p33893 .nil))) (by decide +kernel)
private theorem row1070 : Covered 1070 1071 :=
  one (certified_pair (j:=1070) (d:=213) p18369581 p18370007 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p18403969 : Nat.Prime 18403969 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (11, 1), (4357, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4357 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p340819 : Nat.Prime 340819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p18404227 : Nat.Prime 18404227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (340819, 1)]) (.cons p2 (.cons p3 (.cons p340819 .nil))) (by decide +kernel)
private theorem row1071 : Covered 1071 1072 :=
  one (certified_pair (j:=1071) (d:=129) p18403969 p18404227 (by decide +kernel))
private theorem p838099 : Nat.Prime 838099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (101, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p461 .nil)))) (by decide +kernel)
private theorem p18438179 : Nat.Prime 18438179 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (838099, 1)]) (.cons p2 (.cons p11 (.cons p838099 .nil))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p18438689 : Nat.Prime 18438689 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1), (2473, 1)]) (.cons p2 (.cons p233 (.cons p2473 .nil))) (by decide +kernel)
private theorem row1072 : Covered 1072 1073 :=
  one (certified_pair (j:=1072) (d:=255) p18438179 p18438689 (by decide +kernel))
private theorem p13009 : Nat.Prime 13009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p18472781 : Nat.Prime 18472781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (13009, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p13009 .nil)))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p66449 : Nat.Prime 66449 :=
  certified_prime (a:=3) (f:=[(2, 4), (4153, 1)]) (.cons p2 (.cons p4153 .nil)) (by decide +kernel)
private theorem p18472823 : Nat.Prime 18472823 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (66449, 1)]) (.cons p2 (.cons p139 (.cons p66449 .nil))) (by decide +kernel)
private theorem row1073 : Covered 1073 1074 :=
  one (certified_pair (j:=1073) (d:=21) p18472781 p18472823 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p106363 : Nat.Prime 106363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p311 .nil)))) (by decide +kernel)
private theorem p18507163 : Nat.Prime 18507163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (106363, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p106363 .nil)))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p18507241 : Nat.Prime 18507241 :=
  certified_prime (a:=46) (f:=[(2, 3), (3, 2), (5, 1), (101, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p509 .nil))))) (by decide +kernel)
private theorem row1074 : Covered 1074 1075 :=
  one (certified_pair (j:=1074) (d:=39) p18507163 p18507241 (by decide +kernel))
private theorem p1854157 : Nat.Prime 1854157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (61, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p149 .nil))))) (by decide +kernel)
private theorem p18541571 : Nat.Prime 18541571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1854157, 1)]) (.cons p2 (.cons p5 (.cons p1854157 .nil))) (by decide +kernel)
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p18541697 : Nat.Prime 18541697 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (8521, 1)]) (.cons p2 (.cons p17 (.cons p8521 .nil))) (by decide +kernel)
private theorem row1075 : Covered 1075 1076 :=
  one (certified_pair (j:=1075) (d:=63) p18541571 p18541697 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p18576059 : Nat.Prime 18576059 :=
  certified_prime (a:=2) (f:=[(2, 1), (1483, 1), (6263, 1)]) (.cons p2 (.cons p1483 (.cons p6263 .nil))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p18576137 : Nat.Prime 18576137 :=
  certified_prime (a:=3) (f:=[(2, 3), (457, 1), (5081, 1)]) (.cons p2 (.cons p457 (.cons p5081 .nil))) (by decide +kernel)
private theorem row1076 : Covered 1076 1077 :=
  one (certified_pair (j:=1076) (d:=39) p18576059 p18576137 (by decide +kernel))
private theorem p140989 : Nat.Prime 140989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p379 .nil)))) (by decide +kernel)
private theorem p18610549 : Nat.Prime 18610549 :=
  certified_prime (a:=21) (f:=[(2, 2), (3, 1), (11, 1), (140989, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p140989 .nil)))) (by decide +kernel)
private theorem p18913 : Nat.Prime 18913 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p75653 : Nat.Prime 75653 :=
  certified_prime (a:=2) (f:=[(2, 2), (18913, 1)]) (.cons p2 (.cons p18913 .nil)) (by decide +kernel)
private theorem p18610639 : Nat.Prime 18610639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (41, 1), (75653, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p75653 .nil)))) (by decide +kernel)
private theorem row1077 : Covered 1077 1078 :=
  one (certified_pair (j:=1077) (d:=45) p18610549 p18610639 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p18645017 : Nat.Prime 18645017 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (61, 1), (2939, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p2939 .nil)))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p18645227 : Nat.Prime 18645227 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (113, 1), (211, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p113 (.cons p211 .nil))))) (by decide +kernel)
private theorem row1078 : Covered 1078 1079 :=
  one (certified_pair (j:=1078) (d:=105) p18645017 p18645227 (by decide +kernel))
private theorem p18679553 : Nat.Prime 18679553 :=
  certified_prime (a:=3) (f:=[(2, 8), (131, 1), (557, 1)]) (.cons p2 (.cons p131 (.cons p557 .nil))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p18679811 : Nat.Prime 18679811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (809, 1), (2309, 1)]) (.cons p2 (.cons p5 (.cons p809 (.cons p2309 .nil)))) (by decide +kernel)
private theorem row1079 : Covered 1079 1080 :=
  one (certified_pair (j:=1079) (d:=129) p18679553 p18679811 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p18714079 : Nat.Prime 18714079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (331, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p349 .nil)))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p18714469 : Nat.Prime 18714469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (79, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 (.cons p1039 .nil))))) (by decide +kernel)
private theorem row1080 : Covered 1080 1081 :=
  one (certified_pair (j:=1080) (d:=195) p18714079 p18714469 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p29023 : Nat.Prime 29023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p691 .nil)))) (by decide +kernel)
private theorem p18748859 : Nat.Prime 18748859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (29023, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p29023 .nil)))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p18748937 : Nat.Prime 18748937 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (97, 1), (653, 1)]) (.cons p2 (.cons p37 (.cons p97 (.cons p653 .nil)))) (by decide +kernel)
private theorem row1081 : Covered 1081 1082 :=
  one (certified_pair (j:=1081) (d:=39) p18748859 p18748937 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p39461 : Nat.Prime 39461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1973, 1)]) (.cons p2 (.cons p5 (.cons p1973 .nil))) (by decide +kernel)
private theorem p18783437 : Nat.Prime 18783437 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (17, 1), (39461, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p39461 .nil)))) (by decide +kernel)
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p1878367 : Nat.Prime 1878367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (6389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6389 .nil)))) (by decide +kernel)
private theorem p18783671 : Nat.Prime 18783671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1878367, 1)]) (.cons p2 (.cons p5 (.cons p1878367 .nil))) (by decide +kernel)
private theorem row1082 : Covered 1082 1083 :=
  one (certified_pair (j:=1082) (d:=117) p18783437 p18783671 (by decide +kernel))
private theorem p285121 : Nat.Prime 285121 :=
  certified_prime (a:=34) (f:=[(2, 6), (3, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p18817987 : Nat.Prime 18817987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (285121, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p285121 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p18818497 : Nat.Prime 18818497 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (37, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p883 .nil)))) (by decide +kernel)
private theorem row1083 : Covered 1083 1084 :=
  one (certified_pair (j:=1083) (d:=255) p18817987 p18818497 (by decide +kernel))
private theorem p13781 : Nat.Prime 13781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4713103 : Nat.Prime 4713103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (13781, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p13781 .nil)))) (by decide +kernel)
private theorem p18852413 : Nat.Prime 18852413 :=
  certified_prime (a:=2) (f:=[(2, 2), (4713103, 1)]) (.cons p2 (.cons p4713103 .nil)) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p18853511 : Nat.Prime 18853511 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (19, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p449 .nil)))))) (by decide +kernel)
private theorem row1084 : Covered 1084 1085 :=
  one (certified_pair (j:=1084) (d:=549) p18852413 p18853511 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p18887639 : Nat.Prime 18887639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 3), (11, 1), (2503, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p18887789 : Nat.Prime 18887789 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (163, 1), (491, 1)]) (.cons p2 (.cons p59 (.cons p163 (.cons p491 .nil)))) (by decide +kernel)
private theorem row1085 : Covered 1085 1086 :=
  one (certified_pair (j:=1085) (d:=75) p18887639 p18887789 (by decide +kernel))
private theorem p6397 : Nat.Prime 6397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p18922327 : Nat.Prime 18922327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (6397, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p6397 .nil))))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1576889 : Nat.Prime 1576889 :=
  certified_prime (a:=3) (f:=[(2, 3), (439, 1), (449, 1)]) (.cons p2 (.cons p439 (.cons p449 .nil))) (by decide +kernel)
private theorem p18922669 : Nat.Prime 18922669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1576889, 1)]) (.cons p2 (.cons p3 (.cons p1576889 .nil))) (by decide +kernel)
private theorem row1086 : Covered 1086 1087 :=
  one (certified_pair (j:=1086) (d:=171) p18922327 p18922669 (by decide +kernel))
private theorem p677041 : Nat.Prime 677041 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p18957149 : Nat.Prime 18957149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (677041, 1)]) (.cons p2 (.cons p7 (.cons p677041 .nil))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p498881 : Nat.Prime 498881 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p1559 .nil))) (by decide +kernel)
private theorem p18957479 : Nat.Prime 18957479 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (498881, 1)]) (.cons p2 (.cons p19 (.cons p498881 .nil))) (by decide +kernel)
private theorem row1087 : Covered 1087 1088 :=
  one (certified_pair (j:=1087) (d:=165) p18957149 p18957479 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p18992027 : Nat.Prime 18992027 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (37, 1), (487, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p37 (.cons p487 .nil))))) (by decide +kernel)
private theorem p18992297 : Nat.Prime 18992297 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (233, 1), (443, 1)]) (.cons p2 (.cons p23 (.cons p233 (.cons p443 .nil)))) (by decide +kernel)
private theorem row1088 : Covered 1088 1089 :=
  one (certified_pair (j:=1088) (d:=135) p18992027 p18992297 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p75503 : Nat.Prime 75503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (5393, 1)]) (.cons p2 (.cons p7 (.cons p5393 .nil))) (by decide +kernel)
private theorem p151007 : Nat.Prime 151007 :=
  certified_prime (a:=5) (f:=[(2, 1), (75503, 1)]) (.cons p2 (.cons p75503 .nil)) (by decide +kernel)
private theorem p19026883 : Nat.Prime 19026883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (151007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151007 .nil)))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p19027201 : Nat.Prime 19027201 :=
  certified_prime (a:=22) (f:=[(2, 8), (3, 1), (5, 2), (991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p991 .nil)))) (by decide +kernel)
private theorem row1089 : Covered 1089 1090 :=
  one (certified_pair (j:=1089) (d:=159) p19026883 p19027201 (by decide +kernel))
private theorem p21661 : Nat.Prime 21661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p19061681 : Nat.Prime 19061681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (21661, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p21661 .nil)))) (by decide +kernel)
private theorem p120647 : Nat.Prime 120647 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (337, 1)]) (.cons p2 (.cons p179 (.cons p337 .nil))) (by decide +kernel)
private theorem p19062227 : Nat.Prime 19062227 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (120647, 1)]) (.cons p2 (.cons p79 (.cons p120647 .nil))) (by decide +kernel)
private theorem row1090 : Covered 1090 1091 :=
  one (certified_pair (j:=1090) (d:=273) p19061681 p19062227 (by decide +kernel))
private theorem p164627 : Nat.Prime 164627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1069, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p19096733 : Nat.Prime 19096733 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (164627, 1)]) (.cons p2 (.cons p29 (.cons p164627 .nil))) (by decide +kernel)
private theorem p232891 : Nat.Prime 232891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p19097063 : Nat.Prime 19097063 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (232891, 1)]) (.cons p2 (.cons p41 (.cons p232891 .nil))) (by decide +kernel)
private theorem row1091 : Covered 1091 1092 :=
  one (certified_pair (j:=1091) (d:=165) p19096733 p19097063 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p83911 : Nat.Prime 83911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p19131709 : Nat.Prime 19131709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (83911, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83911 .nil)))) (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p19132039 : Nat.Prime 19132039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (17, 1), (6947, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p6947 .nil)))) (by decide +kernel)
private theorem row1092 : Covered 1092 1093 :=
  one (certified_pair (j:=1092) (d:=165) p19131709 p19132039 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p1197907 : Nat.Prime 1197907 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (3767, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p3767 .nil)))) (by decide +kernel)
private theorem p19166513 : Nat.Prime 19166513 :=
  certified_prime (a:=3) (f:=[(2, 4), (1197907, 1)]) (.cons p2 (.cons p1197907 .nil)) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p19167251 : Nat.Prime 19167251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (43, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1783 .nil)))) (by decide +kernel)
private theorem row1093 : Covered 1093 1094 :=
  one (certified_pair (j:=1093) (d:=369) p19166513 p19167251 (by decide +kernel))
private theorem p20341 : Nat.Prime 20341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p9600953 : Nat.Prime 9600953 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (20341, 1)]) (.cons p2 (.cons p59 (.cons p20341 .nil))) (by decide +kernel)
private theorem p19201907 : Nat.Prime 19201907 :=
  certified_prime (a:=2) (f:=[(2, 1), (9600953, 1)]) (.cons p2 (.cons p9600953 .nil)) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p92317 : Nat.Prime 92317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 .nil)))) (by decide +kernel)
private theorem p19201937 : Nat.Prime 19201937 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (92317, 1)]) (.cons p2 (.cons p13 (.cons p92317 .nil))) (by decide +kernel)
private theorem row1094 : Covered 1094 1095 :=
  one (certified_pair (j:=1094) (d:=15) p19201907 p19201937 (by decide +kernel))
private theorem p19236961 : Nat.Prime 19236961 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (5, 1), (61, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p73 .nil))))) (by decide +kernel)
private theorem p29147 : Nat.Prime 29147 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3206171 : Nat.Prime 3206171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (29147, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29147 .nil)))) (by decide +kernel)
private theorem p19237027 : Nat.Prime 19237027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3206171, 1)]) (.cons p2 (.cons p3 (.cons p3206171 .nil))) (by decide +kernel)
private theorem row1095 : Covered 1095 1096 :=
  one (certified_pair (j:=1095) (d:=33) p19236961 p19237027 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p17207 : Nat.Prime 17207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p1229 .nil))) (by decide +kernel)
private theorem p9635921 : Nat.Prime 9635921 :=
  certified_prime (a:=15) (f:=[(2, 4), (5, 1), (7, 1), (17207, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17207 .nil)))) (by decide +kernel)
private theorem p19271843 : Nat.Prime 19271843 :=
  certified_prime (a:=2) (f:=[(2, 1), (9635921, 1)]) (.cons p2 (.cons p9635921 .nil)) (by decide +kernel)
private theorem p54751 : Nat.Prime 54751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p19272353 : Nat.Prime 19272353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (54751, 1)]) (.cons p2 (.cons p11 (.cons p54751 .nil))) (by decide +kernel)
private theorem row1096 : Covered 1096 1097 :=
  one (certified_pair (j:=1096) (d:=255) p19271843 p19272353 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p19307111 : Nat.Prime 19307111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (31, 1), (61, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p61 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p18353 : Nat.Prime 18353 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (37, 1)]) (.cons p2 (.cons p31 (.cons p37 .nil))) (by decide +kernel)
private theorem p19307357 : Nat.Prime 19307357 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (18353, 1)]) (.cons p2 (.cons p263 (.cons p18353 .nil))) (by decide +kernel)
private theorem row1097 : Covered 1097 1098 :=
  one (certified_pair (j:=1097) (d:=123) p19307111 p19307357 (by decide +kernel))
private theorem p153511 : Nat.Prime 153511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p19342387 : Nat.Prime 19342387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (153511, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p153511 .nil)))) (by decide +kernel)
private theorem p19342417 : Nat.Prime 19342417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (10891, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p10891 .nil)))) (by decide +kernel)
private theorem row1098 : Covered 1098 1099 :=
  one (certified_pair (j:=1098) (d:=15) p19342387 p19342417 (by decide +kernel))
private theorem p484439 : Nat.Prime 484439 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 2), (131, 1)]) (.cons p2 (.cons p43 (.cons p131 .nil))) (by decide +kernel)
private theorem p968879 : Nat.Prime 968879 :=
  certified_prime (a:=7) (f:=[(2, 1), (484439, 1)]) (.cons p2 (.cons p484439 .nil)) (by decide +kernel)
private theorem p19377581 : Nat.Prime 19377581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (968879, 1)]) (.cons p2 (.cons p5 (.cons p968879 .nil))) (by decide +kernel)
private theorem p880801 : Nat.Prime 880801 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p367 .nil)))) (by decide +kernel)
private theorem p19377623 : Nat.Prime 19377623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (880801, 1)]) (.cons p2 (.cons p11 (.cons p880801 .nil))) (by decide +kernel)
private theorem row1099 : Covered 1099 1100 :=
  one (certified_pair (j:=1099) (d:=21) p19377581 p19377623 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p19412567 : Nat.Prime 19412567 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (359, 1), (1423, 1)]) (.cons p2 (.cons p19 (.cons p359 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p27733 : Nat.Prime 27733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p2311 .nil))) (by decide +kernel)
private theorem p19413101 : Nat.Prime 19413101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (27733, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p27733 .nil)))) (by decide +kernel)
private theorem row1100 : Covered 1100 1101 :=
  one (certified_pair (j:=1100) (d:=267) p19412567 p19413101 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p24371 : Nat.Prime 24371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2437, 1)]) (.cons p2 (.cons p5 (.cons p2437 .nil))) (by decide +kernel)
private theorem p19448059 : Nat.Prime 19448059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (24371, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p24371 .nil))))) (by decide +kernel)
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p19448137 : Nat.Prime 19448137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (17, 1), (15889, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p15889 .nil)))) (by decide +kernel)
private theorem row1101 : Covered 1101 1102 :=
  one (certified_pair (j:=1101) (d:=39) p19448059 p19448137 (by decide +kernel))
private theorem p11953 : Nat.Prime 11953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p19483391 : Nat.Prime 19483391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (163, 1), (11953, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p11953 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p19483397 : Nat.Prime 19483397 :=
  certified_prime (a:=2) (f:=[(2, 2), (2207, 2)]) (.cons p2 (.cons p2207 .nil)) (by decide +kernel)
private theorem row1102 : Covered 1102 1103 :=
  one (certified_pair (j:=1102) (d:=3) p19483391 p19483397 (by decide +kernel))
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p19518311 : Nat.Prime 19518311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (53, 1), (5261, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p5261 .nil))))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p19519133 : Nat.Prime 19519133 :=
  certified_prime (a:=2) (f:=[(2, 2), (509, 1), (9587, 1)]) (.cons p2 (.cons p509 (.cons p9587 .nil))) (by decide +kernel)
private theorem row1103 : Covered 1103 1104 :=
  one (certified_pair (j:=1103) (d:=411) p19518311 p19519133 (by decide +kernel))
private theorem p93113 : Nat.Prime 93113 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (113, 1)]) (.cons p2 (.cons p103 (.cons p113 .nil))) (by decide +kernel)
private theorem p19553731 : Nat.Prime 19553731 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (93113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p93113 .nil))))) (by decide +kernel)
private theorem p50923 : Nat.Prime 50923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p19554433 : Nat.Prime 19554433 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (50923, 1)]) (.cons p2 (.cons p3 (.cons p50923 .nil))) (by decide +kernel)
private theorem row1104 : Covered 1104 1105 :=
  one (certified_pair (j:=1104) (d:=351) p19553731 p19554433 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p9794723 : Nat.Prime 9794723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (241, 1), (2903, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p2903 .nil)))) (by decide +kernel)
private theorem p19589447 : Nat.Prime 19589447 :=
  certified_prime (a:=5) (f:=[(2, 1), (9794723, 1)]) (.cons p2 (.cons p9794723 .nil)) (by decide +kernel)
private theorem p19589501 : Nat.Prime 19589501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (29, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p193 .nil))))) (by decide +kernel)
private theorem row1105 : Covered 1105 1106 :=
  one (certified_pair (j:=1105) (d:=27) p19589447 p19589501 (by decide +kernel))
private theorem p110251 : Nat.Prime 110251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p19624679 : Nat.Prime 19624679 :=
  certified_prime (a:=7) (f:=[(2, 1), (89, 1), (110251, 1)]) (.cons p2 (.cons p89 (.cons p110251 .nil))) (by decide +kernel)
private theorem p700897 : Nat.Prime 700897 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 1), (7, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p19625117 : Nat.Prime 19625117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (700897, 1)]) (.cons p2 (.cons p7 (.cons p700897 .nil))) (by decide +kernel)
private theorem row1106 : Covered 1106 1107 :=
  one (certified_pair (j:=1106) (d:=219) p19624679 p19625117 (by decide +kernel))
private theorem p19660321 : Nat.Prime 19660321 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 4), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p105701 : Nat.Prime 105701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p19660387 : Nat.Prime 19660387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (105701, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p105701 .nil)))) (by decide +kernel)
private theorem row1107 : Covered 1107 1108 :=
  one (certified_pair (j:=1107) (d:=33) p19660321 p19660387 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p19695827 : Nat.Prime 19695827 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (41, 1), (71, 1), (199, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p71 (.cons p199 .nil))))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p19695857 : Nat.Prime 19695857 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (67, 1), (967, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p967 .nil)))) (by decide +kernel)
private theorem row1108 : Covered 1108 1109 :=
  one (certified_pair (j:=1108) (d:=15) p19695827 p19695857 (by decide +kernel))
private theorem p19731251 : Nat.Prime 19731251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 5), (7, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p8167 : Nat.Prime 8167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p19731473 : Nat.Prime 19731473 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1), (8167, 1)]) (.cons p2 (.cons p151 (.cons p8167 .nil))) (by decide +kernel)
private theorem row1109 : Covered 1109 1110 :=
  one (certified_pair (j:=1109) (d:=111) p19731251 p19731473 (by decide +kernel))
private theorem p12479 : Nat.Prime 12479 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p367 .nil))) (by decide +kernel)
private theorem p19766737 : Nat.Prime 19766737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (11, 1), (12479, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12479 .nil)))) (by decide +kernel)
private theorem p19767091 : Nat.Prime 19767091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (17, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p113 .nil)))))) (by decide +kernel)
private theorem row1110 : Covered 1110 1111 :=
  one (certified_pair (j:=1110) (d:=177) p19766737 p19767091 (by decide +kernel))
private theorem p1414463 : Nat.Prime 1414463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (1423, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p19802483 : Nat.Prime 19802483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1414463, 1)]) (.cons p2 (.cons p7 (.cons p1414463 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p19802513 : Nat.Prime 19802513 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1), (4567, 1)]) (.cons p2 (.cons p271 (.cons p4567 .nil))) (by decide +kernel)
private theorem row1111 : Covered 1111 1112 :=
  one (certified_pair (j:=1111) (d:=15) p19802483 p19802513 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p19837931 : Nat.Prime 19837931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (167, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167 (.cons p1697 .nil))))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1239893 : Nat.Prime 1239893 :=
  certified_prime (a:=2) (f:=[(2, 2), (401, 1), (773, 1)]) (.cons p2 (.cons p401 (.cons p773 .nil))) (by decide +kernel)
private theorem p2479787 : Nat.Prime 2479787 :=
  certified_prime (a:=2) (f:=[(2, 1), (1239893, 1)]) (.cons p2 (.cons p1239893 .nil)) (by decide +kernel)
private theorem p19838297 : Nat.Prime 19838297 :=
  certified_prime (a:=3) (f:=[(2, 3), (2479787, 1)]) (.cons p2 (.cons p2479787 .nil)) (by decide +kernel)
private theorem row1112 : Covered 1112 1113 :=
  one (certified_pair (j:=1112) (d:=183) p19837931 p19838297 (by decide +kernel))
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p19873687 : Nat.Prime 19873687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (5701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p5701 .nil))))) (by decide +kernel)
private theorem p10223 : Nat.Prime 10223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p19 (.cons p269 .nil))) (by decide +kernel)
private theorem p61339 : Nat.Prime 61339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10223, 1)]) (.cons p2 (.cons p3 (.cons p10223 .nil))) (by decide +kernel)
private theorem p19873837 : Nat.Prime 19873837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (61339, 1)]) (.cons p2 (.cons p3 (.cons p61339 .nil))) (by decide +kernel)
private theorem row1113 : Covered 1113 1114 :=
  one (certified_pair (j:=1113) (d:=75) p19873687 p19873837 (by decide +kernel))
private theorem p42181 : Nat.Prime 42181 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p19909433 : Nat.Prime 19909433 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (42181, 1)]) (.cons p2 (.cons p59 (.cons p42181 .nil))) (by decide +kernel)
private theorem p19909451 : Nat.Prime 19909451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (53, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p683 .nil))))) (by decide +kernel)
private theorem row1114 : Covered 1114 1115 :=
  one (certified_pair (j:=1114) (d:=9) p19909433 p19909451 (by decide +kernel))
private theorem p16189 : Nat.Prime 16189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2493107 : Nat.Prime 2493107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (16189, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p16189 .nil)))) (by decide +kernel)
private theorem p19944857 : Nat.Prime 19944857 :=
  certified_prime (a:=3) (f:=[(2, 3), (2493107, 1)]) (.cons p2 (.cons p2493107 .nil)) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p19945451 : Nat.Prime 19945451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 3), (1163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1163 .nil)))) (by decide +kernel)
private theorem row1115 : Covered 1115 1116 :=
  one (certified_pair (j:=1115) (d:=297) p19944857 p19945451 (by decide +kernel))
private theorem p22501 : Nat.Prime 22501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p19980889 : Nat.Prime 19980889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (37, 1), (22501, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p22501 .nil)))) (by decide +kernel)
private theorem p19980907 : Nat.Prime 19980907 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (131, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 (.cons p2311 .nil))))) (by decide +kernel)
private theorem row1116 : Covered 1116 1117 :=
  one (certified_pair (j:=1116) (d:=9) p19980889 p19980907 (by decide +kernel))
private theorem p232751 : Nat.Prime 232751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 3), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p20016587 : Nat.Prime 20016587 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (232751, 1)]) (.cons p2 (.cons p43 (.cons p232751 .nil))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p20016761 : Nat.Prime 20016761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (4591, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p4591 .nil)))) (by decide +kernel)
private theorem row1117 : Covered 1117 1118 :=
  one (certified_pair (j:=1117) (d:=87) p20016587 p20016761 (by decide +kernel))
private theorem p20052341 : Nat.Prime 20052341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (29, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p98297 : Nat.Prime 98297 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1117, 1)]) (.cons p2 (.cons p11 (.cons p1117 .nil))) (by decide +kernel)
private theorem p589783 : Nat.Prime 589783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (98297, 1)]) (.cons p2 (.cons p3 (.cons p98297 .nil))) (by decide +kernel)
private theorem p20052623 : Nat.Prime 20052623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (589783, 1)]) (.cons p2 (.cons p17 (.cons p589783 .nil))) (by decide +kernel)
private theorem row1118 : Covered 1118 1119 :=
  one (certified_pair (j:=1118) (d:=141) p20052341 p20052623 (by decide +kernel))
private theorem p93001 : Nat.Prime 93001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p558007 : Nat.Prime 558007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (93001, 1)]) (.cons p2 (.cons p3 (.cons p93001 .nil))) (by decide +kernel)
private theorem p20088253 : Nat.Prime 20088253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (558007, 1)]) (.cons p2 (.cons p3 (.cons p558007 .nil))) (by decide +kernel)
private theorem p20088391 : Nat.Prime 20088391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 2), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row1119 : Covered 1119 1120 :=
  one (certified_pair (j:=1119) (d:=69) p20088253 p20088391 (by decide +kernel))
private theorem p2012419 : Nat.Prime 2012419 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (83, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p449 .nil)))) (by decide +kernel)
private theorem p20124191 : Nat.Prime 20124191 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (2012419, 1)]) (.cons p2 (.cons p5 (.cons p2012419 .nil))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p20124197 : Nat.Prime 20124197 :=
  certified_prime (a:=2) (f:=[(2, 2), (2243, 2)]) (.cons p2 (.cons p2243 .nil)) (by decide +kernel)
private theorem row1120 : Covered 1120 1121 :=
  one (certified_pair (j:=1120) (d:=3) p20124191 p20124197 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p20159933 : Nat.Prime 20159933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (317, 1), (1223, 1)]) (.cons p2 (.cons p13 (.cons p317 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p1008013 : Nat.Prime 1008013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p503 .nil)))) (by decide +kernel)
private theorem p10080131 : Nat.Prime 10080131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1008013, 1)]) (.cons p2 (.cons p5 (.cons p1008013 .nil))) (by decide +kernel)
private theorem p20160263 : Nat.Prime 20160263 :=
  certified_prime (a:=5) (f:=[(2, 1), (10080131, 1)]) (.cons p2 (.cons p10080131 .nil)) (by decide +kernel)
private theorem row1121 : Covered 1121 1122 :=
  one (certified_pair (j:=1121) (d:=165) p20159933 p20160263 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p20195869 : Nat.Prime 20195869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 2), (1987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p102001 : Nat.Prime 102001 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 1), (5, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p20196199 : Nat.Prime 20196199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (102001, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p102001 .nil)))) (by decide +kernel)
private theorem row1122 : Covered 1122 1123 :=
  one (certified_pair (j:=1122) (d:=165) p20195869 p20196199 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p206447 : Nat.Prime 206447 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (947, 1)]) (.cons p2 (.cons p109 (.cons p947 .nil))) (by decide +kernel)
private theorem p20231807 : Nat.Prime 20231807 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 2), (206447, 1)]) (.cons p2 (.cons p7 (.cons p206447 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p20232197 : Nat.Prime 20232197 :=
  certified_prime (a:=2) (f:=[(2, 2), (787, 1), (6427, 1)]) (.cons p2 (.cons p787 (.cons p6427 .nil))) (by decide +kernel)
private theorem row1123 : Covered 1123 1124 :=
  one (certified_pair (j:=1123) (d:=195) p20231807 p20232197 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p138821 : Nat.Prime 138821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p631 .nil)))) (by decide +kernel)
private theorem p20267867 : Nat.Prime 20267867 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (138821, 1)]) (.cons p2 (.cons p73 (.cons p138821 .nil))) (by decide +kernel)
private theorem p20268137 : Nat.Prime 20268137 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (43, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 (.cons p443 .nil))))) (by decide +kernel)
private theorem row1124 : Covered 1124 1125 :=
  one (certified_pair (j:=1124) (d:=135) p20267867 p20268137 (by decide +kernel))
private theorem p20303947 : Nat.Prime 20303947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (13, 1), (31, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p311 .nil))))) (by decide +kernel)
private theorem p20304121 : Nat.Prime 20304121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (37, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 (.cons p269 .nil)))))) (by decide +kernel)
private theorem row1125 : Covered 1125 1126 :=
  one (certified_pair (j:=1125) (d:=87) p20303947 p20304121 (by decide +kernel))
private theorem p49369 : Nat.Prime 49369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p20340029 : Nat.Prime 20340029 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (49369, 1)]) (.cons p2 (.cons p103 (.cons p49369 .nil))) (by decide +kernel)
private theorem p20340167 : Nat.Prime 20340167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (269, 1), (491, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p269 (.cons p491 .nil))))) (by decide +kernel)
private theorem row1126 : Covered 1126 1127 :=
  one (certified_pair (j:=1126) (d:=69) p20340029 p20340167 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p203761 : Nat.Prime 203761 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p20376101 : Nat.Prime 20376101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (203761, 1)]) (.cons p2 (.cons p5 (.cons p203761 .nil))) (by decide +kernel)
private theorem p20376287 : Nat.Prime 20376287 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (47, 1), (173, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p173 (.cons p179 .nil))))) (by decide +kernel)
private theorem row1127 : Covered 1127 1128 :=
  one (certified_pair (j:=1127) (d:=93) p20376101 p20376287 (by decide +kernel))
private theorem p20412181 : Nat.Prime 20412181 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 2), (5, 1), (151, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p751 .nil))))) (by decide +kernel)
private theorem p16759 : Nat.Prime 16759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p20412463 : Nat.Prime 20412463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (16759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p16759 .nil))))) (by decide +kernel)
private theorem row1128 : Covered 1128 1129 :=
  one (certified_pair (j:=1128) (d:=141) p20412181 p20412463 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p20448227 : Nat.Prime 20448227 :=
  certified_prime (a:=2) (f:=[(2, 1), (1201, 1), (8513, 1)]) (.cons p2 (.cons p1201 (.cons p8513 .nil))) (by decide +kernel)
private theorem p20448737 : Nat.Prime 20448737 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (43, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p193 .nil))))) (by decide +kernel)
private theorem row1129 : Covered 1129 1130 :=
  one (certified_pair (j:=1129) (d:=255) p20448227 p20448737 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20484617 : Nat.Prime 20484617 :=
  certified_prime (a:=3) (f:=[(2, 3), (1091, 1), (2347, 1)]) (.cons p2 (.cons p1091 (.cons p2347 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p20484731 : Nat.Prime 20484731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (10091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p10091 .nil))))) (by decide +kernel)
private theorem row1130 : Covered 1130 1131 :=
  one (certified_pair (j:=1130) (d:=57) p20484617 p20484731 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p20520859 : Nat.Prime 20520859 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (47, 1), (53, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p53 (.cons p1373 .nil))))) (by decide +kernel)
private theorem p20520937 : Nat.Prime 20520937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (257, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p1109 .nil)))) (by decide +kernel)
private theorem row1131 : Covered 1131 1132 :=
  one (certified_pair (j:=1131) (d:=39) p20520859 p20520937 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p2055709 : Nat.Prime 2055709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (17, 1), (3359, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3359 .nil)))) (by decide +kernel)
private theorem p20557091 : Nat.Prime 20557091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2055709, 1)]) (.cons p2 (.cons p5 (.cons p2055709 .nil))) (by decide +kernel)
private theorem p20557217 : Nat.Prime 20557217 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (23, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p31 (.cons p53 .nil))))) (by decide +kernel)
private theorem row1132 : Covered 1132 1133 :=
  one (certified_pair (j:=1132) (d:=63) p20557091 p20557217 (by decide +kernel))
private theorem p20593427 : Nat.Prime 20593427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (47, 1), (263, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p47 (.cons p263 .nil))))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p20593457 : Nat.Prime 20593457 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (181, 1), (547, 1)]) (.cons p2 (.cons p13 (.cons p181 (.cons p547 .nil)))) (by decide +kernel)
private theorem row1133 : Covered 1133 1134 :=
  one (certified_pair (j:=1133) (d:=15) p20593427 p20593457 (by decide +kernel))
private theorem p20629657 : Nat.Prime 20629657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p20629867 : Nat.Prime 20629867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p971 (.cons p3541 .nil)))) (by decide +kernel)
private theorem row1134 : Covered 1134 1135 :=
  one (certified_pair (j:=1134) (d:=105) p20629657 p20629867 (by decide +kernel))
private theorem p116101 : Nat.Prime 116101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p20665979 : Nat.Prime 20665979 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (116101, 1)]) (.cons p2 (.cons p89 (.cons p116101 .nil))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p20666249 : Nat.Prime 20666249 :=
  certified_prime (a:=3) (f:=[(2, 3), (839, 1), (3079, 1)]) (.cons p2 (.cons p839 (.cons p3079 .nil))) (by decide +kernel)
private theorem row1135 : Covered 1135 1136 :=
  one (certified_pair (j:=1135) (d:=135) p20665979 p20666249 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p20702477 : Nat.Prime 20702477 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (211, 1), (1291, 1)]) (.cons p2 (.cons p19 (.cons p211 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p10351259 : Nat.Prime 10351259 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (229, 1), (233, 1)]) (.cons p2 (.cons p97 (.cons p229 (.cons p233 .nil)))) (by decide +kernel)
private theorem p20702519 : Nat.Prime 20702519 :=
  certified_prime (a:=13) (f:=[(2, 1), (10351259, 1)]) (.cons p2 (.cons p10351259 .nil)) (by decide +kernel)
private theorem row1136 : Covered 1136 1137 :=
  one (certified_pair (j:=1136) (d:=21) p20702477 p20702519 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p20738689 : Nat.Prime 20738689 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (53, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p20739139 : Nat.Prime 20739139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1), (4889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p4889 .nil))))) (by decide +kernel)
private theorem row1137 : Covered 1137 1138 :=
  one (certified_pair (j:=1137) (d:=225) p20738689 p20739139 (by decide +kernel))
private theorem p122207 : Nat.Prime 122207 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (29, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p20775191 : Nat.Prime 20775191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (122207, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p122207 .nil)))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p225821 : Nat.Prime 225821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (1613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p20775533 : Nat.Prime 20775533 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (225821, 1)]) (.cons p2 (.cons p23 (.cons p225821 .nil))) (by decide +kernel)
private theorem row1138 : Covered 1138 1139 :=
  one (certified_pair (j:=1138) (d:=171) p20775191 p20775533 (by decide +kernel))
private theorem p15439 : Nat.Prime 15439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p20811773 : Nat.Prime 20811773 :=
  certified_prime (a:=2) (f:=[(2, 2), (337, 1), (15439, 1)]) (.cons p2 (.cons p337 (.cons p15439 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p17489 : Nat.Prime 17489 :=
  certified_prime (a:=3) (f:=[(2, 4), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p20811911 : Nat.Prime 20811911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (17489, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p17489 .nil))))) (by decide +kernel)
private theorem row1139 : Covered 1139 1140 :=
  one (certified_pair (j:=1139) (d:=69) p20811773 p20811911 (by decide +kernel))
private theorem p315881 : Nat.Prime 315881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p149 .nil)))) (by decide +kernel)
private theorem p20848147 : Nat.Prime 20848147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (315881, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p315881 .nil)))) (by decide +kernel)
private theorem p86869 : Nat.Prime 86869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p20848561 : Nat.Prime 20848561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (86869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p86869 .nil)))) (by decide +kernel)
private theorem row1140 : Covered 1140 1141 :=
  one (certified_pair (j:=1140) (d:=207) p20848147 p20848561 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p372941 : Nat.Prime 372941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (643, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p643 .nil)))) (by decide +kernel)
private theorem p20884697 : Nat.Prime 20884697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (372941, 1)]) (.cons p2 (.cons p7 (.cons p372941 .nil))) (by decide +kernel)
private theorem p803273 : Nat.Prime 803273 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p79 .nil)))) (by decide +kernel)
private theorem p20885099 : Nat.Prime 20885099 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (803273, 1)]) (.cons p2 (.cons p13 (.cons p803273 .nil))) (by decide +kernel)
private theorem row1141 : Covered 1141 1142 :=
  one (certified_pair (j:=1141) (d:=201) p20884697 p20885099 (by decide +kernel))
private theorem p20921429 : Nat.Prime 20921429 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (71, 1), (181, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p71 (.cons p181 .nil))))) (by decide +kernel)
private theorem p177301 : Nat.Prime 177301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p20921519 : Nat.Prime 20921519 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 1), (177301, 1)]) (.cons p2 (.cons p59 (.cons p177301 .nil))) (by decide +kernel)
private theorem row1142 : Covered 1142 1143 :=
  one (certified_pair (j:=1142) (d:=45) p20921429 p20921519 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p22391 : Nat.Prime 22391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p2239 .nil))) (by decide +kernel)
private theorem p582167 : Nat.Prime 582167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (22391, 1)]) (.cons p2 (.cons p13 (.cons p22391 .nil))) (by decide +kernel)
private theorem p20958013 : Nat.Prime 20958013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (582167, 1)]) (.cons p2 (.cons p3 (.cons p582167 .nil))) (by decide +kernel)
private theorem p139721 : Nat.Prime 139721 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p499 .nil)))) (by decide +kernel)
private theorem p20958151 : Nat.Prime 20958151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (139721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139721 .nil)))) (by decide +kernel)
private theorem row1143 : Covered 1143 1144 :=
  one (certified_pair (j:=1143) (d:=69) p20958013 p20958151 (by decide +kernel))
private theorem p17041 : Nat.Prime 17041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1499609 : Nat.Prime 1499609 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17041, 1)]) (.cons p2 (.cons p11 (.cons p17041 .nil))) (by decide +kernel)
private theorem p20994527 : Nat.Prime 20994527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1499609, 1)]) (.cons p2 (.cons p7 (.cons p1499609 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p8647 : Nat.Prime 8647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p20994917 : Nat.Prime 20994917 :=
  certified_prime (a:=2) (f:=[(2, 2), (607, 1), (8647, 1)]) (.cons p2 (.cons p607 (.cons p8647 .nil))) (by decide +kernel)
private theorem row1144 : Covered 1144 1145 :=
  one (certified_pair (j:=1144) (d:=195) p20994527 p20994917 (by decide +kernel))
private theorem p876301 : Nat.Prime 876301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (23, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p127 .nil))))) (by decide +kernel)
private theorem p5257807 : Nat.Prime 5257807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (876301, 1)]) (.cons p2 (.cons p3 (.cons p876301 .nil))) (by decide +kernel)
private theorem p21031229 : Nat.Prime 21031229 :=
  certified_prime (a:=2) (f:=[(2, 2), (5257807, 1)]) (.cons p2 (.cons p5257807 .nil)) (by decide +kernel)
private theorem p244553 : Nat.Prime 244553 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p397 .nil)))) (by decide +kernel)
private theorem p21031559 : Nat.Prime 21031559 :=
  certified_prime (a:=37) (f:=[(2, 1), (43, 1), (244553, 1)]) (.cons p2 (.cons p43 (.cons p244553 .nil))) (by decide +kernel)
private theorem row1145 : Covered 1145 1146 :=
  one (certified_pair (j:=1145) (d:=165) p21031229 p21031559 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p42821 : Nat.Prime 42821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2141, 1)]) (.cons p2 (.cons p5 (.cons p2141 .nil))) (by decide +kernel)
private theorem p21067933 : Nat.Prime 21067933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (42821, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p42821 .nil)))) (by decide +kernel)
private theorem p130051 : Nat.Prime 130051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p21068263 : Nat.Prime 21068263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (130051, 1)]) (.cons p2 (.cons p3 (.cons p130051 .nil))) (by decide +kernel)
private theorem row1146 : Covered 1146 1147 :=
  one (certified_pair (j:=1146) (d:=165) p21067933 p21068263 (by decide +kernel))
private theorem p34261 : Nat.Prime 34261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p571 .nil)))) (by decide +kernel)
private theorem p753743 : Nat.Prime 753743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (34261, 1)]) (.cons p2 (.cons p11 (.cons p34261 .nil))) (by decide +kernel)
private theorem p1507487 : Nat.Prime 1507487 :=
  certified_prime (a:=5) (f:=[(2, 1), (753743, 1)]) (.cons p2 (.cons p753743 .nil)) (by decide +kernel)
private theorem p21104819 : Nat.Prime 21104819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1507487, 1)]) (.cons p2 (.cons p7 (.cons p1507487 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1319053 : Nat.Prime 1319053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p383 .nil))))) (by decide +kernel)
private theorem p21104849 : Nat.Prime 21104849 :=
  certified_prime (a:=3) (f:=[(2, 4), (1319053, 1)]) (.cons p2 (.cons p1319053 .nil)) (by decide +kernel)
private theorem row1147 : Covered 1147 1148 :=
  one (certified_pair (j:=1147) (d:=15) p21104819 p21104849 (by decide +kernel))
private theorem p199447 : Nat.Prime 199447 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (2557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p21141383 : Nat.Prime 21141383 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (199447, 1)]) (.cons p2 (.cons p53 (.cons p199447 .nil))) (by decide +kernel)
private theorem p151013 : Nat.Prime 151013 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1987, 1)]) (.cons p2 (.cons p19 (.cons p1987 .nil))) (by decide +kernel)
private theorem p21141821 : Nat.Prime 21141821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (151013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151013 .nil)))) (by decide +kernel)
private theorem row1148 : Covered 1148 1149 :=
  one (certified_pair (j:=1148) (d:=219) p21141383 p21141821 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p21178063 : Nat.Prime 21178063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (29, 2), (1399, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1399 .nil)))) (by decide +kernel)
private theorem p32089 : Nat.Prime 32089 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem p21178741 : Nat.Prime 21178741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (32089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p32089 .nil))))) (by decide +kernel)
private theorem row1149 : Covered 1149 1150 :=
  one (certified_pair (j:=1149) (d:=339) p21178063 p21178741 (by decide +kernel))
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p21215231 : Nat.Prime 21215231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (241, 1), (8803, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p8803 .nil)))) (by decide +kernel)
private theorem p21215237 : Nat.Prime 21215237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 4), (47, 2)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem row1150 : Covered 1150 1151 :=
  one (certified_pair (j:=1150) (d:=3) p21215231 p21215237 (by decide +kernel))
private theorem p379501 : Nat.Prime 379501 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 3), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p10626029 : Nat.Prime 10626029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379501, 1)]) (.cons p2 (.cons p7 (.cons p379501 .nil))) (by decide +kernel)
private theorem p21252059 : Nat.Prime 21252059 :=
  certified_prime (a:=2) (f:=[(2, 1), (10626029, 1)]) (.cons p2 (.cons p10626029 .nil)) (by decide +kernel)
private theorem p23509 : Nat.Prime 23509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p21252137 : Nat.Prime 21252137 :=
  certified_prime (a:=3) (f:=[(2, 3), (113, 1), (23509, 1)]) (.cons p2 (.cons p113 (.cons p23509 .nil))) (by decide +kernel)
private theorem row1151 : Covered 1151 1152 :=
  one (certified_pair (j:=1151) (d:=39) p21252059 p21252137 (by decide +kernel))
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p21288991 : Nat.Prime 21288991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (9721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p9721 .nil))))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p21288997 : Nat.Prime 21288997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (769, 2)]) (.cons p2 (.cons p3 (.cons p769 .nil))) (by decide +kernel)
private theorem row1152 : Covered 1152 1153 :=
  one (certified_pair (j:=1152) (d:=3) p21288991 p21288997 (by decide +kernel))
private theorem p1332841 : Nat.Prime 1332841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p383 .nil))))) (by decide +kernel)
private theorem p21325457 : Nat.Prime 21325457 :=
  certified_prime (a:=3) (f:=[(2, 4), (1332841, 1)]) (.cons p2 (.cons p1332841 .nil)) (by decide +kernel)
private theorem p12457 : Nat.Prime 12457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p10663193 : Nat.Prime 10663193 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1), (12457, 1)]) (.cons p2 (.cons p107 (.cons p12457 .nil))) (by decide +kernel)
private theorem p21326387 : Nat.Prime 21326387 :=
  certified_prime (a:=2) (f:=[(2, 1), (10663193, 1)]) (.cons p2 (.cons p10663193 .nil)) (by decide +kernel)
private theorem row1153 : Covered 1153 1154 :=
  one (certified_pair (j:=1153) (d:=465) p21325457 p21326387 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p5340679 : Nat.Prime 5340679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (101, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p1259 .nil))))) (by decide +kernel)
private theorem p21362717 : Nat.Prime 21362717 :=
  certified_prime (a:=2) (f:=[(2, 2), (5340679, 1)]) (.cons p2 (.cons p5340679 .nil)) (by decide +kernel)
private theorem p232207 : Nat.Prime 232207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (229, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p229 .nil)))) (by decide +kernel)
private theorem p10681523 : Nat.Prime 10681523 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (232207, 1)]) (.cons p2 (.cons p23 (.cons p232207 .nil))) (by decide +kernel)
private theorem p21363047 : Nat.Prime 21363047 :=
  certified_prime (a:=5) (f:=[(2, 1), (10681523, 1)]) (.cons p2 (.cons p10681523 .nil)) (by decide +kernel)
private theorem row1154 : Covered 1154 1155 :=
  one (certified_pair (j:=1154) (d:=165) p21362717 p21363047 (by decide +kernel))
private theorem p1188851 : Nat.Prime 1188851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p59 .nil))))) (by decide +kernel)
private theorem p21399319 : Nat.Prime 21399319 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (1188851, 1)]) (.cons p2 (.cons p3 (.cons p1188851 .nil))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p21400429 : Nat.Prime 21400429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (107, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p2381 .nil))))) (by decide +kernel)
private theorem row1155 : Covered 1155 1156 :=
  one (certified_pair (j:=1155) (d:=555) p21399319 p21400429 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p2679587 : Nat.Prime 2679587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (14723, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p14723 .nil)))) (by decide +kernel)
private theorem p21436697 : Nat.Prime 21436697 :=
  certified_prime (a:=3) (f:=[(2, 3), (2679587, 1)]) (.cons p2 (.cons p2679587 .nil)) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p16339 : Nat.Prime 16339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p65357 : Nat.Prime 65357 :=
  certified_prime (a:=2) (f:=[(2, 2), (16339, 1)]) (.cons p2 (.cons p16339 .nil)) (by decide +kernel)
private theorem p10718549 : Nat.Prime 10718549 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (65357, 1)]) (.cons p2 (.cons p41 (.cons p65357 .nil))) (by decide +kernel)
private theorem p21437099 : Nat.Prime 21437099 :=
  certified_prime (a:=2) (f:=[(2, 1), (10718549, 1)]) (.cons p2 (.cons p10718549 .nil)) (by decide +kernel)
private theorem row1156 : Covered 1156 1157 :=
  one (certified_pair (j:=1156) (d:=201) p21436697 p21437099 (by decide +kernel))
private theorem p2684207 : Nat.Prime 2684207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (10091, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p10091 .nil)))) (by decide +kernel)
private theorem p21473657 : Nat.Prime 21473657 :=
  certified_prime (a:=3) (f:=[(2, 3), (2684207, 1)]) (.cons p2 (.cons p2684207 .nil)) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p21474251 : Nat.Prime 21474251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2), (1753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1753 .nil)))) (by decide +kernel)
private theorem row1157 : Covered 1157 1158 :=
  one (certified_pair (j:=1157) (d:=297) p21473657 p21474251 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p21510991 : Nat.Prime 21510991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (457, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 (.cons p523 .nil))))) (by decide +kernel)
private theorem p59753 : Nat.Prime 59753 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1792591 : Nat.Prime 1792591 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (59753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59753 .nil)))) (by decide +kernel)
private theorem p21511093 : Nat.Prime 21511093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1792591, 1)]) (.cons p2 (.cons p3 (.cons p1792591 .nil))) (by decide +kernel)
private theorem row1158 : Covered 1158 1159 :=
  one (certified_pair (j:=1158) (d:=51) p21510991 p21511093 (by decide +kernel))
private theorem p48751 : Nat.Prime 48751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p21547943 : Nat.Prime 21547943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (48751, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p48751 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p21548381 : Nat.Prime 21548381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (149, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p149 (.cons p1033 .nil))))) (by decide +kernel)
private theorem row1159 : Covered 1159 1160 :=
  one (certified_pair (j:=1159) (d:=219) p21547943 p21548381 (by decide +kernel))
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p21585041 : Nat.Prime 21585041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (11731, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p11731 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p21585587 : Nat.Prime 21585587 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (233, 1), (4211, 1)]) (.cons p2 (.cons p11 (.cons p233 (.cons p4211 .nil)))) (by decide +kernel)
private theorem row1160 : Covered 1160 1161 :=
  one (certified_pair (j:=1160) (d:=273) p21585041 p21585587 (by decide +kernel))
private theorem p21622273 : Nat.Prime 21622273 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (7, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2011 .nil)))) (by decide +kernel)
private theorem p21622723 : Nat.Prime 21622723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (43, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p43 (.cons p401 .nil)))))) (by decide +kernel)
private theorem row1161 : Covered 1161 1162 :=
  one (certified_pair (j:=1161) (d:=225) p21622273 p21622723 (by decide +kernel))
private theorem p52571 : Nat.Prime 52571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p751 .nil)))) (by decide +kernel)
private theorem p105143 : Nat.Prime 105143 :=
  certified_prime (a:=5) (f:=[(2, 1), (52571, 1)]) (.cons p2 (.cons p52571 .nil)) (by decide +kernel)
private theorem p21659459 : Nat.Prime 21659459 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (105143, 1)]) (.cons p2 (.cons p103 (.cons p105143 .nil))) (by decide +kernel)
private theorem p21659969 : Nat.Prime 21659969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 2), (2797, 1)]) (.cons p2 (.cons p11 (.cons p2797 .nil))) (by decide +kernel)
private theorem row1162 : Covered 1162 1163 :=
  one (certified_pair (j:=1162) (d:=255) p21659459 p21659969 (by decide +kernel))
private theorem p834497 : Nat.Prime 834497 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p21696923 : Nat.Prime 21696923 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (834497, 1)]) (.cons p2 (.cons p13 (.cons p834497 .nil))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p21697001 : Nat.Prime 21697001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (13, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1669 .nil)))) (by decide +kernel)
private theorem row1163 : Covered 1163 1164 :=
  one (certified_pair (j:=1163) (d:=39) p21696923 p21697001 (by decide +kernel))
private theorem p9433 : Nat.Prime 9433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p56599 : Nat.Prime 56599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9433, 1)]) (.cons p2 (.cons p3 (.cons p9433 .nil))) (by decide +kernel)
private theorem p21734017 : Nat.Prime 21734017 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (56599, 1)]) (.cons p2 (.cons p3 (.cons p56599 .nil))) (by decide +kernel)
private theorem p21734467 : Nat.Prime 21734467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (37, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p37 (.cons p443 .nil)))))) (by decide +kernel)
private theorem row1164 : Covered 1164 1165 :=
  one (certified_pair (j:=1164) (d:=225) p21734017 p21734467 (by decide +kernel))
private theorem p13147 : Nat.Prime 13147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p5442859 : Nat.Prime 5442859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (13147, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p13147 .nil)))) (by decide +kernel)
private theorem p21771437 : Nat.Prime 21771437 :=
  certified_prime (a:=2) (f:=[(2, 2), (5442859, 1)]) (.cons p2 (.cons p5442859 .nil)) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p2177167 : Nat.Prime 2177167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (3329, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p3329 .nil)))) (by decide +kernel)
private theorem p21771671 : Nat.Prime 21771671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2177167, 1)]) (.cons p2 (.cons p5 (.cons p2177167 .nil))) (by decide +kernel)
private theorem row1165 : Covered 1165 1166 :=
  one (certified_pair (j:=1165) (d:=117) p21771437 p21771671 (by decide +kernel))
private theorem p63031 : Nat.Prime 63031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p191 .nil))))) (by decide +kernel)
private theorem p21808727 : Nat.Prime 21808727 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (63031, 1)]) (.cons p2 (.cons p173 (.cons p63031 .nil))) (by decide +kernel)
private theorem p908711 : Nat.Prime 908711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (751, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p751 .nil)))) (by decide +kernel)
private theorem p5452267 : Nat.Prime 5452267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (908711, 1)]) (.cons p2 (.cons p3 (.cons p908711 .nil))) (by decide +kernel)
private theorem p21809069 : Nat.Prime 21809069 :=
  certified_prime (a:=2) (f:=[(2, 2), (5452267, 1)]) (.cons p2 (.cons p5452267 .nil)) (by decide +kernel)
private theorem row1166 : Covered 1166 1167 :=
  one (certified_pair (j:=1166) (d:=171) p21808727 p21809069 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p21846151 : Nat.Prime 21846151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (43, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p21846397 : Nat.Prime 21846397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (29, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p29 (.cons p439 .nil)))))) (by decide +kernel)
private theorem row1167 : Covered 1167 1168 :=
  one (certified_pair (j:=1167) (d:=123) p21846151 p21846397 (by decide +kernel))
private theorem p48847 : Nat.Prime 48847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p21883457 : Nat.Prime 21883457 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (48847, 1)]) (.cons p2 (.cons p7 (.cons p48847 .nil))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p994723 : Nat.Prime 994723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (193, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p859 .nil)))) (by decide +kernel)
private theorem p21883907 : Nat.Prime 21883907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (994723, 1)]) (.cons p2 (.cons p11 (.cons p994723 .nil))) (by decide +kernel)
private theorem row1168 : Covered 1168 1169 :=
  one (certified_pair (j:=1168) (d:=225) p21883457 p21883907 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p21921017 : Nat.Prime 21921017 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (131, 1), (1609, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p39569 : Nat.Prime 39569 :=
  certified_prime (a:=3) (f:=[(2, 4), (2473, 1)]) (.cons p2 (.cons p2473 .nil)) (by decide +kernel)
private theorem p21921227 : Nat.Prime 21921227 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (39569, 1)]) (.cons p2 (.cons p277 (.cons p39569 .nil))) (by decide +kernel)
private theorem row1169 : Covered 1169 1170 :=
  one (certified_pair (j:=1169) (d:=105) p21921017 p21921227 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p21958579 : Nat.Prime 21958579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (991, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p65353 : Nat.Prime 65353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 .nil)))) (by decide +kernel)
private theorem p21958609 : Nat.Prime 21958609 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (65353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p65353 .nil)))) (by decide +kernel)
private theorem row1170 : Covered 1170 1171 :=
  one (certified_pair (j:=1170) (d:=15) p21958579 p21958609 (by decide +kernel))
private theorem p323467 : Nat.Prime 323467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p10997879 : Nat.Prime 10997879 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (323467, 1)]) (.cons p2 (.cons p17 (.cons p323467 .nil))) (by decide +kernel)
private theorem p21995759 : Nat.Prime 21995759 :=
  certified_prime (a:=7) (f:=[(2, 1), (10997879, 1)]) (.cons p2 (.cons p10997879 .nil)) (by decide +kernel)
private theorem p21996437 : Nat.Prime 21996437 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (4201, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p4201 .nil))))) (by decide +kernel)
private theorem row1171 : Covered 1171 1172 :=
  one (certified_pair (j:=1171) (d:=339) p21995759 p21996437 (by decide +kernel))
private theorem p22033601 : Nat.Prime 22033601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (47, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p293 .nil)))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p22033667 : Nat.Prime 22033667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (241, 1), (2689, 1)]) (.cons p2 (.cons p17 (.cons p241 (.cons p2689 .nil)))) (by decide +kernel)
private theorem row1172 : Covered 1172 1173 :=
  one (certified_pair (j:=1172) (d:=33) p22033601 p22033667 (by decide +kernel))
private theorem p102181 : Nat.Prime 102181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p131 .nil))))) (by decide +kernel)
private theorem p22071097 : Nat.Prime 22071097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (102181, 1)]) (.cons p2 (.cons p3 (.cons p102181 .nil))) (by decide +kernel)
private theorem p159937 : Nat.Prime 159937 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p22071307 : Nat.Prime 22071307 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (23, 1), (159937, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p159937 .nil)))) (by decide +kernel)
private theorem row1173 : Covered 1173 1174 :=
  one (certified_pair (j:=1173) (d:=105) p22071097 p22071307 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p22108631 : Nat.Prime 22108631 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1163, 1), (1901, 1)]) (.cons p2 (.cons p5 (.cons p1163 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p43867 : Nat.Prime 43867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2437, 1)]) (.cons p2 (.cons p3 (.cons p2437 .nil))) (by decide +kernel)
private theorem p5527243 : Nat.Prime 5527243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (43867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43867 .nil)))) (by decide +kernel)
private theorem p22108973 : Nat.Prime 22108973 :=
  certified_prime (a:=2) (f:=[(2, 2), (5527243, 1)]) (.cons p2 (.cons p5527243 .nil)) (by decide +kernel)
private theorem row1174 : Covered 1174 1175 :=
  one (certified_pair (j:=1174) (d:=171) p22108631 p22108973 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p181523 : Nat.Prime 181523 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p223 .nil)))) (by decide +kernel)
private theorem p22145807 : Nat.Prime 22145807 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (181523, 1)]) (.cons p2 (.cons p61 (.cons p181523 .nil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p22147061 : Nat.Prime 22147061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (103, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p103 (.cons p827 .nil))))) (by decide +kernel)
private theorem row1175 : Covered 1175 1176 :=
  one (certified_pair (j:=1175) (d:=627) p22145807 p22147061 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p22184017 : Nat.Prime 22184017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (12491, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p12491 .nil)))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p3697363 : Nat.Prime 3697363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p569 .nil)))) (by decide +kernel)
private theorem p22184179 : Nat.Prime 22184179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3697363, 1)]) (.cons p2 (.cons p3 (.cons p3697363 .nil))) (by decide +kernel)
private theorem row1176 : Covered 1176 1177 :=
  one (certified_pair (j:=1176) (d:=81) p22184017 p22184179 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p11110769 : Nat.Prime 11110769 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1), (7159, 1)]) (.cons p2 (.cons p97 (.cons p7159 .nil))) (by decide +kernel)
private theorem p22221539 : Nat.Prime 22221539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11110769, 1)]) (.cons p2 (.cons p11110769 .nil)) (by decide +kernel)
private theorem p22222049 : Nat.Prime 22222049 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (109, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p109 (.cons p277 .nil)))) (by decide +kernel)
private theorem row1177 : Covered 1177 1178 :=
  one (certified_pair (j:=1177) (d:=255) p22221539 p22222049 (by decide +kernel))
private theorem p22259381 : Nat.Prime 22259381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (43, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p43 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10987 : Nat.Prime 10987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p1831 .nil))) (by decide +kernel)
private theorem p22259663 : Nat.Prime 22259663 :=
  certified_prime (a:=5) (f:=[(2, 1), (1013, 1), (10987, 1)]) (.cons p2 (.cons p1013 (.cons p10987 .nil))) (by decide +kernel)
private theorem row1178 : Covered 1178 1179 :=
  one (certified_pair (j:=1178) (d:=141) p22259381 p22259663 (by decide +kernel))
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p22297213 : Nat.Prime 22297213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (3847, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p3847 .nil))))) (by decide +kernel)
private theorem p22297351 : Nat.Prime 22297351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (23, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p281 .nil))))) (by decide +kernel)
private theorem row1179 : Covered 1179 1180 :=
  one (certified_pair (j:=1179) (d:=69) p22297213 p22297351 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p1595357 : Nat.Prime 1595357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (227, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p251 .nil)))) (by decide +kernel)
private theorem p22334999 : Nat.Prime 22334999 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1595357, 1)]) (.cons p2 (.cons p7 (.cons p1595357 .nil))) (by decide +kernel)
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p46147 : Nat.Prime 46147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7691, 1)]) (.cons p2 (.cons p3 (.cons p7691 .nil))) (by decide +kernel)
private theorem p22335149 : Nat.Prime 22335149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (46147, 1)]) (.cons p2 (.cons p11 (.cons p46147 .nil))) (by decide +kernel)
private theorem row1180 : Covered 1180 1181 :=
  one (certified_pair (j:=1180) (d:=75) p22334999 p22335149 (by decide +kernel))
private theorem p63559 : Nat.Prime 63559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p22372769 : Nat.Prime 22372769 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (63559, 1)]) (.cons p2 (.cons p11 (.cons p63559 .nil))) (by decide +kernel)
private theorem p860501 : Nat.Prime 860501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (1721, 1)]) (.cons p2 (.cons p5 (.cons p1721 .nil))) (by decide +kernel)
private theorem p22373027 : Nat.Prime 22373027 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (860501, 1)]) (.cons p2 (.cons p13 (.cons p860501 .nil))) (by decide +kernel)
private theorem row1181 : Covered 1181 1182 :=
  one (certified_pair (j:=1181) (d:=129) p22372769 p22373027 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p22410601 : Nat.Prime 22410601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (41, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p911 .nil))))) (by decide +kernel)
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p533593 : Nat.Prime 533593 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7411, 1)]) (.cons p2 (.cons p3 (.cons p7411 .nil))) (by decide +kernel)
private theorem p22410907 : Nat.Prime 22410907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (533593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p533593 .nil)))) (by decide +kernel)
private theorem row1182 : Covered 1182 1183 :=
  one (certified_pair (j:=1182) (d:=153) p22410601 p22410907 (by decide +kernel))
private theorem p280603 : Nat.Prime 280603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p131 .nil))))) (by decide +kernel)
private theorem p11224121 : Nat.Prime 11224121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (280603, 1)]) (.cons p2 (.cons p5 (.cons p280603 .nil))) (by decide +kernel)
private theorem p22448243 : Nat.Prime 22448243 :=
  certified_prime (a:=2) (f:=[(2, 1), (11224121, 1)]) (.cons p2 (.cons p11224121 .nil)) (by decide +kernel)
private theorem p280613 : Nat.Prime 280613 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 2), (73, 1)]) (.cons p2 (.cons p31 (.cons p73 .nil))) (by decide +kernel)
private theorem p22449041 : Nat.Prime 22449041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (280613, 1)]) (.cons p2 (.cons p5 (.cons p280613 .nil))) (by decide +kernel)
private theorem row1183 : Covered 1183 1184 :=
  one (certified_pair (j:=1183) (d:=399) p22448243 p22449041 (by decide +kernel))
private theorem p22486547 : Nat.Prime 22486547 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (313, 1), (2113, 1)]) (.cons p2 (.cons p17 (.cons p313 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p10567 : Nat.Prime 10567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p22486577 : Nat.Prime 22486577 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (10567, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p10567 .nil)))) (by decide +kernel)
private theorem row1184 : Covered 1184 1185 :=
  one (certified_pair (j:=1184) (d:=15) p22486547 p22486577 (by decide +kernel))
private theorem p58657 : Nat.Prime 58657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p22524289 : Nat.Prime 22524289 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (58657, 1)]) (.cons p2 (.cons p3 (.cons p58657 .nil))) (by decide +kernel)
private theorem p61543 : Nat.Prime 61543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 .nil)))) (by decide +kernel)
private theorem p22524739 : Nat.Prime 22524739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (61543, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p61543 .nil)))) (by decide +kernel)
private theorem row1185 : Covered 1185 1186 :=
  one (certified_pair (j:=1185) (d:=225) p22524289 p22524739 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p22562429 : Nat.Prime 22562429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (311, 1), (2591, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p2591 .nil)))) (by decide +kernel)
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p22562567 : Nat.Prime 22562567 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (127, 1), (6833, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p6833 .nil)))) (by decide +kernel)
private theorem row1186 : Covered 1186 1187 :=
  one (certified_pair (j:=1186) (d:=69) p22562429 p22562567 (by decide +kernel))
private theorem p12841 : Nat.Prime 12841 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p128411 : Nat.Prime 128411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12841, 1)]) (.cons p2 (.cons p5 (.cons p12841 .nil))) (by decide +kernel)
private theorem p22600337 : Nat.Prime 22600337 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (128411, 1)]) (.cons p2 (.cons p11 (.cons p128411 .nil))) (by decide +kernel)
private theorem p16993 : Nat.Prime 16993 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p22600691 : Nat.Prime 22600691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (16993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p16993 .nil))))) (by decide +kernel)
private theorem row1187 : Covered 1187 1188 :=
  one (certified_pair (j:=1187) (d:=177) p22600337 p22600691 (by decide +kernel))
private theorem p22638397 : Nat.Prime 22638397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (41, 1), (47, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p47 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p22638727 : Nat.Prime 22638727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (43, 1), (2659, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p2659 .nil))))) (by decide +kernel)
private theorem row1188 : Covered 1188 1189 :=
  one (certified_pair (j:=1188) (d:=165) p22638397 p22638727 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p22676447 : Nat.Prime 22676447 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (619, 1), (1409, 1)]) (.cons p2 (.cons p13 (.cons p619 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p62299 : Nat.Prime 62299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3461, 1)]) (.cons p2 (.cons p3 (.cons p3461 .nil))) (by decide +kernel)
private theorem p22676837 : Nat.Prime 22676837 :=
  certified_prime (a:=11) (f:=[(2, 2), (7, 1), (13, 1), (62299, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p62299 .nil)))) (by decide +kernel)
private theorem row1189 : Covered 1189 1190 :=
  one (certified_pair (j:=1189) (d:=195) p22676447 p22676837 (by decide +kernel))
private theorem p22714721 : Nat.Prime 22714721 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (17, 1), (1193, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p11357393 : Nat.Prime 11357393 :=
  certified_prime (a:=3) (f:=[(2, 4), (263, 1), (2699, 1)]) (.cons p2 (.cons p263 (.cons p2699 .nil))) (by decide +kernel)
private theorem p22714787 : Nat.Prime 22714787 :=
  certified_prime (a:=2) (f:=[(2, 1), (11357393, 1)]) (.cons p2 (.cons p11357393 .nil)) (by decide +kernel)
private theorem row1190 : Covered 1190 1191 :=
  one (certified_pair (j:=1190) (d:=33) p22714721 p22714787 (by decide +kernel))
private theorem p22752649 : Nat.Prime 22752649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (251, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p22753147 : Nat.Prime 22753147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 2), (19, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p1181 .nil))))) (by decide +kernel)
private theorem row1191 : Covered 1191 1192 :=
  one (certified_pair (j:=1191) (d:=249) p22752649 p22753147 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p2848871 : Nat.Prime 2848871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (347, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p821 .nil)))) (by decide +kernel)
private theorem p22790969 : Nat.Prime 22790969 :=
  certified_prime (a:=3) (f:=[(2, 3), (2848871, 1)]) (.cons p2 (.cons p2848871 .nil)) (by decide +kernel)
private theorem p2848897 : Nat.Prime 2848897 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (2473, 1)]) (.cons p2 (.cons p3 (.cons p2473 .nil))) (by decide +kernel)
private theorem p11395589 : Nat.Prime 11395589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2848897, 1)]) (.cons p2 (.cons p2848897 .nil)) (by decide +kernel)
private theorem p22791179 : Nat.Prime 22791179 :=
  certified_prime (a:=2) (f:=[(2, 1), (11395589, 1)]) (.cons p2 (.cons p11395589 .nil)) (by decide +kernel)
private theorem row1192 : Covered 1192 1193 :=
  one (certified_pair (j:=1192) (d:=105) p22790969 p22791179 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p22829033 : Nat.Prime 22829033 :=
  certified_prime (a:=5) (f:=[(2, 3), (19, 1), (29, 1), (5179, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p5179 .nil)))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p22829531 : Nat.Prime 22829531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (181, 1), (12613, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p12613 .nil)))) (by decide +kernel)
private theorem row1193 : Covered 1193 1194 :=
  one (certified_pair (j:=1193) (d:=249) p22829033 p22829531 (by decide +kernel))
private theorem p952813 : Nat.Prime 952813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p199 .nil))))) (by decide +kernel)
private theorem p22867513 : Nat.Prime 22867513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (952813, 1)]) (.cons p2 (.cons p3 (.cons p952813 .nil))) (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p108893 : Nat.Prime 108893 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (3889, 1)]) (.cons p2 (.cons p7 (.cons p3889 .nil))) (by decide +kernel)
private theorem p22867531 : Nat.Prime 22867531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (108893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p108893 .nil))))) (by decide +kernel)
private theorem row1194 : Covered 1194 1195 :=
  one (certified_pair (j:=1194) (d:=9) p22867513 p22867531 (by decide +kernel))
private theorem p22679 : Nat.Prime 22679 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p22905791 : Nat.Prime 22905791 :=
  certified_prime (a:=43) (f:=[(2, 1), (5, 1), (101, 1), (22679, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p22679 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p22905797 : Nat.Prime 22905797 :=
  certified_prime (a:=2) (f:=[(2, 2), (2393, 2)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem row1195 : Covered 1195 1196 :=
  one (certified_pair (j:=1195) (d:=3) p22905791 p22905797 (by decide +kernel))
private theorem p441229 : Nat.Prime 441229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p443 .nil)))) (by decide +kernel)
private theorem p22943909 : Nat.Prime 22943909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (441229, 1)]) (.cons p2 (.cons p13 (.cons p441229 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p22944287 : Nat.Prime 22944287 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (79, 1), (7643, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p7643 .nil)))) (by decide +kernel)
private theorem row1196 : Covered 1196 1197 :=
  one (certified_pair (j:=1196) (d:=189) p22943909 p22944287 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p45599 : Nat.Prime 45599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3257, 1)]) (.cons p2 (.cons p7 (.cons p3257 .nil))) (by decide +kernel)
private theorem p91199 : Nat.Prime 91199 :=
  certified_prime (a:=11) (f:=[(2, 1), (45599, 1)]) (.cons p2 (.cons p45599 .nil)) (by decide +kernel)
private theorem p22982149 : Nat.Prime 22982149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (7, 1), (91199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p91199 .nil)))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p22982719 : Nat.Prime 22982719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (47, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p47 (.cons p239 .nil)))))) (by decide +kernel)
private theorem row1197 : Covered 1197 1198 :=
  one (certified_pair (j:=1197) (d:=285) p22982149 p22982719 (by decide +kernel))
private theorem p143879 : Nat.Prime 143879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p239 .nil)))) (by decide +kernel)
private theorem p11510321 : Nat.Prime 11510321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (143879, 1)]) (.cons p2 (.cons p5 (.cons p143879 .nil))) (by decide +kernel)
private theorem p23020643 : Nat.Prime 23020643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11510321, 1)]) (.cons p2 (.cons p11510321 .nil)) (by decide +kernel)
private theorem p143881 : Nat.Prime 143881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p109 .nil))))) (by decide +kernel)
private theorem p23020961 : Nat.Prime 23020961 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (143881, 1)]) (.cons p2 (.cons p5 (.cons p143881 .nil))) (by decide +kernel)
private theorem row1198 : Covered 1198 1199 :=
  one (certified_pair (j:=1198) (d:=159) p23020643 p23020961 (by decide +kernel))
private theorem p11529431 : Nat.Prime 11529431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (281, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p281 (.cons p373 .nil))))) (by decide +kernel)
private theorem p23058863 : Nat.Prime 23058863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11529431, 1)]) (.cons p2 (.cons p11529431 .nil)) (by decide +kernel)
private theorem p8669 : Nat.Prime 8669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p23059541 : Nat.Prime 23059541 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (8669, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p8669 .nil))))) (by decide +kernel)
private theorem row1199 : Covered 1199 1200 :=
  one (certified_pair (j:=1199) (d:=339) p23058863 p23059541 (by decide +kernel))
private theorem p9973 : Nat.Prime 9973 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p23097469 : Nat.Prime 23097469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (193, 1), (9973, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p9973 .nil)))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p23097799 : Nat.Prime 23097799 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 4), (17, 1), (8387, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p8387 .nil)))) (by decide +kernel)
private theorem row1200 : Covered 1200 1201 :=
  one (certified_pair (j:=1200) (d:=165) p23097469 p23097799 (by decide +kernel))
private theorem p262909 : Nat.Prime 262909 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (67, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p109 .nil)))) (by decide +kernel)
private theorem p23135993 : Nat.Prime 23135993 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (262909, 1)]) (.cons p2 (.cons p11 (.cons p262909 .nil))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p23136203 : Nat.Prime 23136203 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (71, 1), (2671, 1)]) (.cons p2 (.cons p61 (.cons p71 (.cons p2671 .nil)))) (by decide +kernel)
private theorem row1201 : Covered 1201 1202 :=
  one (certified_pair (j:=1201) (d:=105) p23135993 p23136203 (by decide +kernel))
private theorem p55441 : Nat.Prime 55441 :=
  certified_prime (a:=38) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p23174339 : Nat.Prime 23174339 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (55441, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p55441 .nil)))) (by decide +kernel)
private theorem p20117 : Nat.Prime 20117 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (107, 1)]) (.cons p2 (.cons p47 (.cons p107 .nil))) (by decide +kernel)
private theorem p362107 : Nat.Prime 362107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (20117, 1)]) (.cons p2 (.cons p3 (.cons p20117 .nil))) (by decide +kernel)
private theorem p23174849 : Nat.Prime 23174849 :=
  certified_prime (a:=3) (f:=[(2, 6), (362107, 1)]) (.cons p2 (.cons p362107 .nil)) (by decide +kernel)
private theorem row1202 : Covered 1202 1203 :=
  one (certified_pair (j:=1202) (d:=255) p23174339 p23174849 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p17747 : Nat.Prime 17747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p19 (.cons p467 .nil))) (by decide +kernel)
private theorem p3868847 : Nat.Prime 3868847 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (17747, 1)]) (.cons p2 (.cons p109 (.cons p17747 .nil))) (by decide +kernel)
private theorem p23213083 : Nat.Prime 23213083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3868847, 1)]) (.cons p2 (.cons p3 (.cons p3868847 .nil))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p23213161 : Nat.Prime 23213161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (3793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3793 .nil))))) (by decide +kernel)
private theorem row1203 : Covered 1203 1204 :=
  one (certified_pair (j:=1203) (d:=39) p23213083 p23213161 (by decide +kernel))
private theorem p252731 : Nat.Prime 252731 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (127, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p199 .nil)))) (by decide +kernel)
private theorem p23251253 : Nat.Prime 23251253 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (252731, 1)]) (.cons p2 (.cons p23 (.cons p252731 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p23252111 : Nat.Prime 23252111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (353, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p353 (.cons p941 .nil))))) (by decide +kernel)
private theorem row1204 : Covered 1204 1205 :=
  one (certified_pair (j:=1204) (d:=429) p23251253 p23252111 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p23289521 : Nat.Prime 23289521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1), (3271, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p3271 .nil)))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p1058683 : Nat.Prime 1058683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p23291027 : Nat.Prime 23291027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1058683, 1)]) (.cons p2 (.cons p11 (.cons p1058683 .nil))) (by decide +kernel)
private theorem row1205 : Covered 1205 1206 :=
  one (certified_pair (j:=1205) (d:=753) p23289521 p23291027 (by decide +kernel))
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p23328517 : Nat.Prime 23328517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (313, 1), (6211, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p6211 .nil)))) (by decide +kernel)
private theorem p185153 : Nat.Prime 185153 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (263, 1)]) (.cons p2 (.cons p11 (.cons p263 .nil))) (by decide +kernel)
private theorem p23329279 : Nat.Prime 23329279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (185153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p185153 .nil)))) (by decide +kernel)
private theorem row1206 : Covered 1206 1207 :=
  one (certified_pair (j:=1206) (d:=381) p23328517 p23329279 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p23367551 : Nat.Prime 23367551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (263, 1), (1777, 1)]) (.cons p2 (.cons p5 (.cons p263 (.cons p1777 .nil)))) (by decide +kernel)
private theorem p23367557 : Nat.Prime 23367557 :=
  certified_prime (a:=2) (f:=[(2, 2), (2417, 2)]) (.cons p2 (.cons p2417 .nil)) (by decide +kernel)
private theorem row1207 : Covered 1207 1208 :=
  one (certified_pair (j:=1207) (d:=3) p23367551 p23367557 (by decide +kernel))
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p23405561 : Nat.Prime 23405561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (157, 1), (3727, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p3727 .nil)))) (by decide +kernel)
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p23406923 : Nat.Prime 23406923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (31, 1), (4903, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p4903 .nil))))) (by decide +kernel)
private theorem row1208 : Covered 1208 1209 :=
  one (certified_pair (j:=1208) (d:=681) p23405561 p23406923 (by decide +kernel))
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p781481 : Nat.Prime 781481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (2791, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p23444431 : Nat.Prime 23444431 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (781481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p781481 .nil)))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p23445493 : Nat.Prime 23445493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p6491 .nil))))) (by decide +kernel)
private theorem row1209 : Covered 1209 1210 :=
  one (certified_pair (j:=1209) (d:=531) p23444431 p23445493 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p11741459 : Nat.Prime 11741459 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (151, 1), (2287, 1)]) (.cons p2 (.cons p17 (.cons p151 (.cons p2287 .nil)))) (by decide +kernel)
private theorem p23482919 : Nat.Prime 23482919 :=
  certified_prime (a:=11) (f:=[(2, 1), (11741459, 1)]) (.cons p2 (.cons p11741459 .nil)) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p23484509 : Nat.Prime 23484509 :=
  certified_prime (a:=2) (f:=[(2, 2), (1489, 1), (3943, 1)]) (.cons p2 (.cons p1489 (.cons p3943 .nil))) (by decide +kernel)
private theorem row1210 : Covered 1210 1211 :=
  one (certified_pair (j:=1210) (d:=795) p23482919 p23484509 (by decide +kernel))
private theorem p9103 : Nat.Prime 9103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p23522153 : Nat.Prime 23522153 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (9103, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p9103 .nil)))) (by decide +kernel)
private theorem p23522843 : Nat.Prime 23522843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (47, 1), (5107, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p5107 .nil)))) (by decide +kernel)
private theorem row1211 : Covered 1211 1212 :=
  one (certified_pair (j:=1211) (d:=345) p23522153 p23522843 (by decide +kernel))
private theorem p261791 : Nat.Prime 261791 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (47, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p557 .nil)))) (by decide +kernel)
private theorem p23561191 : Nat.Prime 23561191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (261791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p261791 .nil)))) (by decide +kernel)
private theorem p13003 : Nat.Prime 13003 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 .nil)))) (by decide +kernel)
private theorem p23561437 : Nat.Prime 23561437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (151, 1), (13003, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p13003 .nil)))) (by decide +kernel)
private theorem row1212 : Covered 1212 1213 :=
  one (certified_pair (j:=1212) (d:=123) p23561191 p23561437 (by decide +kernel))
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p23599913 : Nat.Prime 23599913 :=
  certified_prime (a:=17) (f:=[(2, 3), (7, 1), (131, 1), (3217, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p3217 .nil)))) (by decide +kernel)
private theorem p18583 : Nat.Prime 18583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p23600411 : Nat.Prime 23600411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (18583, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p18583 .nil)))) (by decide +kernel)
private theorem row1213 : Covered 1213 1214 :=
  one (certified_pair (j:=1213) (d:=249) p23599913 p23600411 (by decide +kernel))
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p23638961 : Nat.Prime 23638961 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (41, 1), (7207, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p7207 .nil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p23639123 : Nat.Prime 23639123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (701, 1), (1297, 1)]) (.cons p2 (.cons p13 (.cons p701 (.cons p1297 .nil)))) (by decide +kernel)
private theorem row1214 : Covered 1214 1215 :=
  one (certified_pair (j:=1214) (d:=81) p23638961 p23639123 (by decide +kernel))
private theorem p23677921 : Nat.Prime 23677921 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 6), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p127301 : Nat.Prime 127301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p23677987 : Nat.Prime 23677987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (127301, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127301 .nil)))) (by decide +kernel)
private theorem row1215 : Covered 1215 1216 :=
  one (certified_pair (j:=1215) (d:=33) p23677921 p23677987 (by decide +kernel))
private theorem p23716793 : Nat.Prime 23716793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (181, 1), (1489, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p85931 : Nat.Prime 85931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p661 .nil)))) (by decide +kernel)
private theorem p515587 : Nat.Prime 515587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (85931, 1)]) (.cons p2 (.cons p3 (.cons p85931 .nil))) (by decide +kernel)
private theorem p23717003 : Nat.Prime 23717003 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (515587, 1)]) (.cons p2 (.cons p23 (.cons p515587 .nil))) (by decide +kernel)
private theorem row1216 : Covered 1216 1217 :=
  one (certified_pair (j:=1216) (d:=105) p23716793 p23717003 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p23755541 : Nat.Prime 23755541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1), (9067, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p9067 .nil)))) (by decide +kernel)
private theorem p194723 : Nat.Prime 194723 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (53, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p167 .nil)))) (by decide +kernel)
private theorem p23756207 : Nat.Prime 23756207 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (194723, 1)]) (.cons p2 (.cons p61 (.cons p194723 .nil))) (by decide +kernel)
private theorem row1217 : Covered 1217 1218 :=
  one (certified_pair (j:=1217) (d:=333) p23755541 p23756207 (by decide +kernel))
private theorem p991453 : Nat.Prime 991453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p23794873 : Nat.Prime 23794873 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (991453, 1)]) (.cons p2 (.cons p3 (.cons p991453 .nil))) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p16187 : Nat.Prime 16187 :=
  certified_prime (a:=2) (f:=[(2, 1), (8093, 1)]) (.cons p2 (.cons p8093 .nil)) (by decide +kernel)
private theorem p23794891 : Nat.Prime 23794891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (16187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p16187 .nil))))) (by decide +kernel)
private theorem row1218 : Covered 1218 1219 :=
  one (certified_pair (j:=1218) (d:=9) p23794873 p23794891 (by decide +kernel))
private theorem p26423 : Nat.Prime 26423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1201, 1)]) (.cons p2 (.cons p11 (.cons p1201 .nil))) (by decide +kernel)
private theorem p23833547 : Nat.Prime 23833547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (26423, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p26423 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p23834297 : Nat.Prime 23834297 :=
  certified_prime (a:=3) (f:=[(2, 3), (541, 1), (5507, 1)]) (.cons p2 (.cons p541 (.cons p5507 .nil))) (by decide +kernel)
private theorem row1219 : Covered 1219 1220 :=
  one (certified_pair (j:=1219) (d:=375) p23833547 p23834297 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p2387299 : Nat.Prime 2387299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p23872991 : Nat.Prime 23872991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2387299, 1)]) (.cons p2 (.cons p5 (.cons p2387299 .nil))) (by decide +kernel)
private theorem p23872997 : Nat.Prime 23872997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (349, 2)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem row1220 : Covered 1220 1221 :=
  one (certified_pair (j:=1220) (d:=3) p23872991 p23872997 (by decide +kernel))
private theorem p23911903 : Nat.Prime 23911903 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 3), (1291, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1992691 : Nat.Prime 1992691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3163 .nil))))) (by decide +kernel)
private theorem p23912293 : Nat.Prime 23912293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1992691, 1)]) (.cons p2 (.cons p3 (.cons p1992691 .nil))) (by decide +kernel)
private theorem row1221 : Covered 1221 1222 :=
  one (certified_pair (j:=1221) (d:=195) p23911903 p23912293 (by decide +kernel))
private theorem p45191 : Nat.Prime 45191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (4519, 1)]) (.cons p2 (.cons p5 (.cons p4519 .nil))) (by decide +kernel)
private theorem p23951231 : Nat.Prime 23951231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (53, 1), (45191, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p45191 .nil)))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p23951237 : Nat.Prime 23951237 :=
  certified_prime (a:=2) (f:=[(2, 2), (2447, 2)]) (.cons p2 (.cons p2447 .nil)) (by decide +kernel)
private theorem row1222 : Covered 1222 1223 :=
  one (certified_pair (j:=1222) (d:=3) p23951231 p23951237 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p23989883 : Nat.Prime 23989883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (463, 1), (3701, 1)]) (.cons p2 (.cons p7 (.cons p463 (.cons p3701 .nil)))) (by decide +kernel)
private theorem p31567 : Nat.Prime 31567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5261, 1)]) (.cons p2 (.cons p3 (.cons p5261 .nil))) (by decide +kernel)
private theorem p23990921 : Nat.Prime 23990921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (31567, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31567 .nil)))) (by decide +kernel)
private theorem row1223 : Covered 1223 1224 :=
  one (certified_pair (j:=1223) (d:=519) p23989883 p23990921 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p10139 : Nat.Prime 10139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p37 (.cons p137 .nil))) (by decide +kernel)
private theorem p24029431 : Nat.Prime 24029431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (79, 1), (10139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p10139 .nil))))) (by decide +kernel)
private theorem p24029773 : Nat.Prime 24029773 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 2), (17, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem row1224 : Covered 1224 1225 :=
  one (certified_pair (j:=1224) (d:=171) p24029431 p24029773 (by decide +kernel))
private theorem p19163 : Nat.Prime 19163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p24068729 : Nat.Prime 24068729 :=
  certified_prime (a:=3) (f:=[(2, 3), (157, 1), (19163, 1)]) (.cons p2 (.cons p157 (.cons p19163 .nil))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p9643 : Nat.Prime 9643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p3008617 : Nat.Prime 3008617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (9643, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9643 .nil)))) (by decide +kernel)
private theorem p12034469 : Nat.Prime 12034469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3008617, 1)]) (.cons p2 (.cons p3008617 .nil)) (by decide +kernel)
private theorem p24068939 : Nat.Prime 24068939 :=
  certified_prime (a:=2) (f:=[(2, 1), (12034469, 1)]) (.cons p2 (.cons p12034469 .nil)) (by decide +kernel)
private theorem row1225 : Covered 1225 1226 :=
  one (certified_pair (j:=1225) (d:=105) p24068729 p24068939 (by decide +kernel))
private theorem p294001 : Nat.Prime 294001 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p24108083 : Nat.Prime 24108083 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (294001, 1)]) (.cons p2 (.cons p41 (.cons p294001 .nil))) (by decide +kernel)
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p24108113 : Nat.Prime 24108113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (11329, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p11329 .nil)))) (by decide +kernel)
private theorem row1226 : Covered 1226 1227 :=
  one (certified_pair (j:=1226) (d:=15) p24108083 p24108113 (by decide +kernel))
private theorem p24147229 : Nat.Prime 24147229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (157, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 (.cons p1831 .nil))))) (by decide +kernel)
private theorem p149059 : Nat.Prime 149059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p24147559 : Nat.Prime 24147559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (149059, 1)]) (.cons p2 (.cons p3 (.cons p149059 .nil))) (by decide +kernel)
private theorem row1227 : Covered 1227 1228 :=
  one (certified_pair (j:=1227) (d:=165) p24147229 p24147559 (by decide +kernel))
private theorem p24186557 : Nat.Prime 24186557 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (139, 1), (1061, 1)]) (.cons p2 (.cons p41 (.cons p139 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p37441 : Nat.Prime 37441 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p24186887 : Nat.Prime 24186887 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (37441, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p37441 .nil)))) (by decide +kernel)
private theorem row1228 : Covered 1228 1229 :=
  one (certified_pair (j:=1228) (d:=165) p24186557 p24186887 (by decide +kernel))
private theorem p28909 : Nat.Prime 28909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p24225743 : Nat.Prime 24225743 :=
  certified_prime (a:=5) (f:=[(2, 1), (419, 1), (28909, 1)]) (.cons p2 (.cons p419 (.cons p28909 .nil))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p24226421 : Nat.Prime 24226421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (277, 1), (4373, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p4373 .nil)))) (by decide +kernel)
private theorem row1229 : Covered 1229 1230 :=
  one (certified_pair (j:=1229) (d:=339) p24225743 p24226421 (by decide +kernel))
private theorem p15319 : Nat.Prime 15319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p183829 : Nat.Prime 183829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (15319, 1)]) (.cons p2 (.cons p3 (.cons p15319 .nil))) (by decide +kernel)
private theorem p24265429 : Nat.Prime 24265429 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (11, 1), (183829, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p183829 .nil)))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p139457 : Nat.Prime 139457 :=
  certified_prime (a:=3) (f:=[(2, 6), (2179, 1)]) (.cons p2 (.cons p2179 .nil)) (by decide +kernel)
private theorem p24265519 : Nat.Prime 24265519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (139457, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p139457 .nil)))) (by decide +kernel)
private theorem row1230 : Covered 1230 1231 :=
  one (certified_pair (j:=1230) (d:=45) p24265429 p24265519 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p24304877 : Nat.Prime 24304877 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1), (1657, 1)]) (.cons p2 (.cons p19 (.cons p193 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p1104769 : Nat.Prime 1104769 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 2), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p24304919 : Nat.Prime 24304919 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (1104769, 1)]) (.cons p2 (.cons p11 (.cons p1104769 .nil))) (by decide +kernel)
private theorem row1231 : Covered 1231 1232 :=
  one (certified_pair (j:=1231) (d:=21) p24304877 p24304919 (by decide +kernel))
private theorem p22541 : Nat.Prime 22541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2434429 : Nat.Prime 2434429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (22541, 1)]) (.cons p2 (.cons p3 (.cons p22541 .nil))) (by decide +kernel)
private theorem p24344291 : Nat.Prime 24344291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2434429, 1)]) (.cons p2 (.cons p5 (.cons p2434429 .nil))) (by decide +kernel)
private theorem p24344417 : Nat.Prime 24344417 :=
  certified_prime (a:=3) (f:=[(2, 5), (751, 1), (1013, 1)]) (.cons p2 (.cons p751 (.cons p1013 .nil))) (by decide +kernel)
private theorem row1232 : Covered 1232 1233 :=
  one (certified_pair (j:=1232) (d:=63) p24344291 p24344417 (by decide +kernel))
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p24383677 : Nat.Prime 24383677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1361, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p1361 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p24384007 : Nat.Prime 24384007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (193, 1), (7019, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p7019 .nil)))) (by decide +kernel)
private theorem row1233 : Covered 1233 1234 :=
  one (certified_pair (j:=1233) (d:=165) p24383677 p24384007 (by decide +kernel))
private theorem p24423233 : Nat.Prime 24423233 :=
  certified_prime (a:=3) (f:=[(2, 6), (263, 1), (1451, 1)]) (.cons p2 (.cons p263 (.cons p1451 .nil))) (by decide +kernel)
private theorem p26839 : Nat.Prime 26839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p24423491 : Nat.Prime 24423491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (26839, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p26839 .nil))))) (by decide +kernel)
private theorem row1234 : Covered 1234 1235 :=
  one (certified_pair (j:=1234) (d:=129) p24423233 p24423491 (by decide +kernel))
private theorem p11059 : Nat.Prime 11059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p24462509 : Nat.Prime 24462509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (11059, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p11059 .nil)))) (by decide +kernel)
private theorem p18229 : Nat.Prime 18229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p24463319 : Nat.Prime 24463319 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (61, 1), (18229, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p18229 .nil)))) (by decide +kernel)
private theorem row1235 : Covered 1235 1236 :=
  one (certified_pair (j:=1235) (d:=405) p24462509 p24463319 (by decide +kernel))
private theorem p24502339 : Nat.Prime 24502339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (17, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p63809 : Nat.Prime 63809 :=
  certified_prime (a:=3) (f:=[(2, 6), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p24502657 : Nat.Prime 24502657 :=
  certified_prime (a:=15) (f:=[(2, 7), (3, 1), (63809, 1)]) (.cons p2 (.cons p3 (.cons p63809 .nil))) (by decide +kernel)
private theorem row1236 : Covered 1236 1237 :=
  one (certified_pair (j:=1236) (d:=159) p24502339 p24502657 (by decide +kernel))
private theorem p613549 : Nat.Prime 613549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p24541961 : Nat.Prime 24541961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (613549, 1)]) (.cons p2 (.cons p5 (.cons p613549 .nil))) (by decide +kernel)
private theorem p24542267 : Nat.Prime 24542267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (193, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p193 (.cons p293 .nil))))) (by decide +kernel)
private theorem row1237 : Covered 1237 1238 :=
  one (certified_pair (j:=1237) (d:=153) p24541961 p24542267 (by decide +kernel))
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p24581741 : Nat.Prime 24581741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (97, 1), (12671, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p12671 .nil)))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p646889 : Nat.Prime 646889 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (7351, 1)]) (.cons p2 (.cons p11 (.cons p7351 .nil))) (by decide +kernel)
private theorem p24581783 : Nat.Prime 24581783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (646889, 1)]) (.cons p2 (.cons p19 (.cons p646889 .nil))) (by decide +kernel)
private theorem row1238 : Covered 1238 1239 :=
  one (certified_pair (j:=1238) (d:=21) p24581741 p24581783 (by decide +kernel))
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p7699 : Nat.Prime 7699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p24621403 : Nat.Prime 24621403 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (7699, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p7699 .nil))))) (by decide +kernel)
private theorem p24621481 : Nat.Prime 24621481 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (5261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p5261 .nil))))) (by decide +kernel)
private theorem row1239 : Covered 1239 1240 :=
  one (certified_pair (j:=1239) (d:=39) p24621403 p24621481 (by decide +kernel))
private theorem p24661127 : Nat.Prime 24661127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (83, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p83 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p24661181 : Nat.Prime 24661181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (701, 1), (1759, 1)]) (.cons p2 (.cons p5 (.cons p701 (.cons p1759 .nil)))) (by decide +kernel)
private theorem row1240 : Covered 1240 1241 :=
  one (certified_pair (j:=1240) (d:=27) p24661127 p24661181 (by decide +kernel))
private theorem p882169 : Nat.Prime 882169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (59, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p89 .nil))))) (by decide +kernel)
private theorem p24700733 : Nat.Prime 24700733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (882169, 1)]) (.cons p2 (.cons p7 (.cons p882169 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p21937 : Nat.Prime 21937 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p24701063 : Nat.Prime 24701063 :=
  certified_prime (a:=5) (f:=[(2, 1), (563, 1), (21937, 1)]) (.cons p2 (.cons p563 (.cons p21937 .nil))) (by decide +kernel)
private theorem row1241 : Covered 1241 1242 :=
  one (certified_pair (j:=1241) (d:=165) p24700733 p24701063 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p24740587 : Nat.Prime 24740587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 2), (2711, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2711 .nil)))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p18743 : Nat.Prime 18743 :=
  certified_prime (a:=5) (f:=[(2, 1), (9371, 1)]) (.cons p2 (.cons p9371 .nil)) (by decide +kernel)
private theorem p24740761 : Nat.Prime 24740761 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (18743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p18743 .nil))))) (by decide +kernel)
private theorem row1242 : Covered 1242 1243 :=
  one (certified_pair (j:=1242) (d:=87) p24740587 p24740761 (by decide +kernel))
private theorem p51199 : Nat.Prime 51199 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p24780317 : Nat.Prime 24780317 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (51199, 1)]) (.cons p2 (.cons p11 (.cons p51199 .nil))) (by decide +kernel)
private theorem p24780647 : Nat.Prime 24780647 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (83, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p83 (.cons p331 .nil))))) (by decide +kernel)
private theorem row1243 : Covered 1243 1244 :=
  one (certified_pair (j:=1243) (d:=165) p24780317 p24780647 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1772873 : Nat.Prime 1772873 :=
  certified_prime (a:=3) (f:=[(2, 3), (167, 1), (1327, 1)]) (.cons p2 (.cons p167 (.cons p1327 .nil))) (by decide +kernel)
private theorem p24820223 : Nat.Prime 24820223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1772873, 1)]) (.cons p2 (.cons p7 (.cons p1772873 .nil))) (by decide +kernel)
private theorem p24820421 : Nat.Prime 24820421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (8329, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p8329 .nil)))) (by decide +kernel)
private theorem row1244 : Covered 1244 1245 :=
  one (certified_pair (j:=1244) (d:=99) p24820223 p24820421 (by decide +kernel))
private theorem p1035829 : Nat.Prime 1035829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p24859897 : Nat.Prime 24859897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1035829, 1)]) (.cons p2 (.cons p3 (.cons p1035829 .nil))) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p24860491 : Nat.Prime 24860491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (337, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 (.cons p2459 .nil))))) (by decide +kernel)
private theorem row1245 : Covered 1245 1246 :=
  one (certified_pair (j:=1245) (d:=297) p24859897 p24860491 (by decide +kernel))
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p24900023 : Nat.Prime 24900023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (271, 1), (6563, 1)]) (.cons p2 (.cons p7 (.cons p271 (.cons p6563 .nil)))) (by decide +kernel)
private theorem p33289 : Nat.Prime 33289 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p24900173 : Nat.Prime 24900173 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (33289, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p33289 .nil)))) (by decide +kernel)
private theorem row1246 : Covered 1246 1247 :=
  one (certified_pair (j:=1246) (d:=75) p24900023 p24900173 (by decide +kernel))
private theorem p24940007 : Nat.Prime 24940007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 2), (83, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 (.cons p127 .nil))))) (by decide +kernel)
private theorem p24940061 : Nat.Prime 24940061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1013, 1), (1231, 1)]) (.cons p2 (.cons p5 (.cons p1013 (.cons p1231 .nil)))) (by decide +kernel)
private theorem row1247 : Covered 1247 1248 :=
  one (certified_pair (j:=1247) (d:=27) p24940007 p24940061 (by decide +kernel))
private theorem p24979753 : Nat.Prime 24979753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 4), (7, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5507 .nil)))) (by decide +kernel)
private theorem p24980251 : Nat.Prime 24980251 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (5, 3), (19, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1753 .nil))))) (by decide +kernel)
private theorem row1248 : Covered 1248 1249 :=
  one (certified_pair (j:=1248) (d:=249) p24979753 p24980251 (by decide +kernel))
private theorem p25019543 : Nat.Prime 25019543 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (31, 1), (67, 1), (317, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p67 (.cons p317 .nil))))) (by decide +kernel)
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p25020461 : Nat.Prime 25020461 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (113, 1), (11071, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p11071 .nil)))) (by decide +kernel)
private theorem row1249 : Covered 1249 1250 :=
  one (certified_pair (j:=1249) (d:=459) p25019543 p25020461 (by decide +kernel))
private theorem p14741 : Nat.Prime 14741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p25059701 : Nat.Prime 25059701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (14741, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p14741 .nil)))) (by decide +kernel)
private theorem p63929 : Nat.Prime 63929 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (131, 1)]) (.cons p2 (.cons p61 (.cons p131 .nil))) (by decide +kernel)
private theorem p127859 : Nat.Prime 127859 :=
  certified_prime (a:=2) (f:=[(2, 1), (63929, 1)]) (.cons p2 (.cons p63929 .nil)) (by decide +kernel)
private theorem p12530183 : Nat.Prime 12530183 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (127859, 1)]) (.cons p2 (.cons p7 (.cons p127859 .nil))) (by decide +kernel)
private theorem p25060367 : Nat.Prime 25060367 :=
  certified_prime (a:=5) (f:=[(2, 1), (12530183, 1)]) (.cons p2 (.cons p12530183 .nil)) (by decide +kernel)
private theorem row1250 : Covered 1250 1251 :=
  one (certified_pair (j:=1250) (d:=333) p25059701 p25060367 (by decide +kernel))
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p25100059 : Nat.Prime 25100059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1), (4643, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p4643 .nil))))) (by decide +kernel)
private theorem p25100137 : Nat.Prime 25100137 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (89, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p3917 .nil)))) (by decide +kernel)
private theorem row1251 : Covered 1251 1252 :=
  one (certified_pair (j:=1251) (d:=39) p25100059 p25100137 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p25140149 : Nat.Prime 25140149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (743, 1), (769, 1)]) (.cons p2 (.cons p11 (.cons p743 (.cons p769 .nil)))) (by decide +kernel)
private theorem p571369 : Nat.Prime 571369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p179 .nil))))) (by decide +kernel)
private theorem p12570119 : Nat.Prime 12570119 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (571369, 1)]) (.cons p2 (.cons p11 (.cons p571369 .nil))) (by decide +kernel)
private theorem p25140239 : Nat.Prime 25140239 :=
  certified_prime (a:=11) (f:=[(2, 1), (12570119, 1)]) (.cons p2 (.cons p12570119 .nil)) (by decide +kernel)
private theorem row1252 : Covered 1252 1253 :=
  one (certified_pair (j:=1252) (d:=45) p25140149 p25140239 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p25179923 : Nat.Prime 25179923 :=
  certified_prime (a:=2) (f:=[(2, 1), (1723, 1), (7307, 1)]) (.cons p2 (.cons p1723 (.cons p7307 .nil))) (by decide +kernel)
private theorem p25180721 : Nat.Prime 25180721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p47 (.cons p181 .nil))))) (by decide +kernel)
private theorem row1253 : Covered 1253 1254 :=
  one (certified_pair (j:=1253) (d:=399) p25179923 p25180721 (by decide +kernel))
private theorem p36551 : Nat.Prime 36551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p25220191 : Nat.Prime 25220191 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (36551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p36551 .nil))))) (by decide +kernel)
private theorem p21893 : Nat.Prime 21893 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (421, 1)]) (.cons p2 (.cons p13 (.cons p421 .nil))) (by decide +kernel)
private theorem p700577 : Nat.Prime 700577 :=
  certified_prime (a:=3) (f:=[(2, 5), (21893, 1)]) (.cons p2 (.cons p21893 .nil)) (by decide +kernel)
private theorem p25220773 : Nat.Prime 25220773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (700577, 1)]) (.cons p2 (.cons p3 (.cons p700577 .nil))) (by decide +kernel)
private theorem row1254 : Covered 1254 1255 :=
  one (certified_pair (j:=1254) (d:=291) p25220191 p25220773 (by decide +kernel))
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p25260401 : Nat.Prime 25260401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (5741, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5741 .nil)))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p32303 : Nat.Prime 32303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p31 (.cons p521 .nil))) (by decide +kernel)
private theorem p25260947 : Nat.Prime 25260947 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (32303, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p32303 .nil)))) (by decide +kernel)
private theorem row1255 : Covered 1255 1256 :=
  one (certified_pair (j:=1255) (d:=273) p25260401 p25260947 (by decide +kernel))
private theorem p25453 : Nat.Prime 25453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p25300283 : Nat.Prime 25300283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (25453, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p25453 .nil)))) (by decide +kernel)
private theorem p19403 : Nat.Prime 19403 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p89 (.cons p109 .nil))) (by decide +kernel)
private theorem p25301513 : Nat.Prime 25301513 :=
  certified_prime (a:=3) (f:=[(2, 3), (163, 1), (19403, 1)]) (.cons p2 (.cons p163 (.cons p19403 .nil))) (by decide +kernel)
private theorem row1256 : Covered 1256 1257 :=
  one (certified_pair (j:=1256) (d:=615) p25300283 p25301513 (by decide +kernel))
private theorem p222289 : Nat.Prime 222289 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (11, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p421 .nil)))) (by decide +kernel)
private theorem p25340947 : Nat.Prime 25340947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (222289, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p222289 .nil)))) (by decide +kernel)
private theorem p25341361 : Nat.Prime 25341361 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (29, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row1257 : Covered 1257 1258 :=
  one (certified_pair (j:=1257) (d:=207) p25340947 p25341361 (by decide +kernel))
private theorem p2538127 : Nat.Prime 2538127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p103 .nil)))) (by decide +kernel)
private theorem p25381271 : Nat.Prime 25381271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2538127, 1)]) (.cons p2 (.cons p5 (.cons p2538127 .nil))) (by decide +kernel)
private theorem p25381613 : Nat.Prime 25381613 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (61, 1), (211, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p61 (.cons p211 .nil))))) (by decide +kernel)
private theorem row1258 : Covered 1258 1259 :=
  one (certified_pair (j:=1258) (d:=171) p25381271 p25381613 (by decide +kernel))
private theorem p28309 : Nat.Prime 28309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 .nil)))) (by decide +kernel)
private theorem p25421483 : Nat.Prime 25421483 :=
  certified_prime (a:=2) (f:=[(2, 1), (449, 1), (28309, 1)]) (.cons p2 (.cons p449 (.cons p28309 .nil))) (by decide +kernel)
private theorem p90793 : Nat.Prime 90793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p25422041 : Nat.Prime 25422041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (90793, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p90793 .nil)))) (by decide +kernel)
private theorem row1259 : Covered 1259 1260 :=
  one (certified_pair (j:=1259) (d:=279) p25421483 p25422041 (by decide +kernel))
private theorem p53717 : Nat.Prime 53717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1033, 1)]) (.cons p2 (.cons p13 (.cons p1033 .nil))) (by decide +kernel)
private theorem p25461859 : Nat.Prime 25461859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (53717, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p53717 .nil)))) (by decide +kernel)
private theorem p88411 : Nat.Prime 88411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p421 .nil))))) (by decide +kernel)
private theorem p25462369 : Nat.Prime 25462369 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (88411, 1)]) (.cons p2 (.cons p3 (.cons p88411 .nil))) (by decide +kernel)
private theorem row1260 : Covered 1260 1261 :=
  one (certified_pair (j:=1260) (d:=255) p25461859 p25462369 (by decide +kernel))
private theorem p23789 : Nat.Prime 23789 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (313, 1)]) (.cons p2 (.cons p19 (.cons p313 .nil))) (by decide +kernel)
private theorem p190313 : Nat.Prime 190313 :=
  certified_prime (a:=3) (f:=[(2, 3), (23789, 1)]) (.cons p2 (.cons p23789 .nil)) (by decide +kernel)
private theorem p25501943 : Nat.Prime 25501943 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (190313, 1)]) (.cons p2 (.cons p67 (.cons p190313 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p354209 : Nat.Prime 354209 :=
  certified_prime (a:=3) (f:=[(2, 5), (11069, 1)]) (.cons p2 (.cons p11069 .nil)) (by decide +kernel)
private theorem p6375763 : Nat.Prime 6375763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (354209, 1)]) (.cons p2 (.cons p3 (.cons p354209 .nil))) (by decide +kernel)
private theorem p25503053 : Nat.Prime 25503053 :=
  certified_prime (a:=2) (f:=[(2, 2), (6375763, 1)]) (.cons p2 (.cons p6375763 .nil)) (by decide +kernel)
private theorem row1261 : Covered 1261 1262 :=
  one (certified_pair (j:=1261) (d:=555) p25501943 p25503053 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p25542689 : Nat.Prime 25542689 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (43, 1), (977, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p977 .nil)))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p25543139 : Nat.Prime 25543139 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (73, 1), (3301, 1)]) (.cons p2 (.cons p53 (.cons p73 (.cons p3301 .nil)))) (by decide +kernel)
private theorem row1262 : Covered 1262 1263 :=
  one (certified_pair (j:=1262) (d:=225) p25542689 p25543139 (by decide +kernel))
private theorem p25582771 : Nat.Prime 25582771 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (41, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p2311 .nil))))) (by decide +kernel)
private theorem p29611 : Nat.Prime 29611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p532999 : Nat.Prime 532999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29611, 1)]) (.cons p2 (.cons p3 (.cons p29611 .nil))) (by decide +kernel)
private theorem p25583953 : Nat.Prime 25583953 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (532999, 1)]) (.cons p2 (.cons p3 (.cons p532999 .nil))) (by decide +kernel)
private theorem row1263 : Covered 1263 1264 :=
  one (certified_pair (j:=1263) (d:=591) p25582771 p25583953 (by decide +kernel))
private theorem p22051 : Nat.Prime 22051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p25623263 : Nat.Prime 25623263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (22051, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p22051 .nil)))) (by decide +kernel)
private theorem p1281221 : Nat.Prime 1281221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (29, 1), (47, 2)]) (.cons p2 (.cons p5 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p25624421 : Nat.Prime 25624421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1281221, 1)]) (.cons p2 (.cons p5 (.cons p1281221 .nil))) (by decide +kernel)
private theorem row1264 : Covered 1264 1265 :=
  one (certified_pair (j:=1264) (d:=579) p25623263 p25624421 (by decide +kernel))
private theorem p63211 : Nat.Prime 63211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p25663667 : Nat.Prime 25663667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (63211, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p63211 .nil)))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p25665041 : Nat.Prime 25665041 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (541, 1), (593, 1)]) (.cons p2 (.cons p5 (.cons p541 (.cons p593 .nil)))) (by decide +kernel)
private theorem row1265 : Covered 1265 1266 :=
  one (certified_pair (j:=1265) (d:=687) p25663667 p25665041 (by decide +kernel))
private theorem p4284103 : Nat.Prime 4284103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (97, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p97 (.cons p433 .nil))))) (by decide +kernel)
private theorem p25704619 : Nat.Prime 25704619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4284103, 1)]) (.cons p2 (.cons p3 (.cons p4284103 .nil))) (by decide +kernel)
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p25705177 : Nat.Prime 25705177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (8053, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p8053 .nil))))) (by decide +kernel)
private theorem row1266 : Covered 1266 1267 :=
  one (certified_pair (j:=1266) (d:=279) p25704619 p25705177 (by decide +kernel))
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14303 : Nat.Prime 14303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7151, 1)]) (.cons p2 (.cons p7151 .nil)) (by decide +kernel)
private theorem p2574541 : Nat.Prime 2574541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (14303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14303 .nil)))) (by decide +kernel)
private theorem p25745411 : Nat.Prime 25745411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2574541, 1)]) (.cons p2 (.cons p5 (.cons p2574541 .nil))) (by decide +kernel)
private theorem p25745537 : Nat.Prime 25745537 :=
  certified_prime (a:=3) (f:=[(2, 7), (197, 1), (1021, 1)]) (.cons p2 (.cons p197 (.cons p1021 .nil))) (by decide +kernel)
private theorem row1267 : Covered 1267 1268 :=
  one (certified_pair (j:=1267) (d:=63) p25745411 p25745537 (by decide +kernel))
private theorem p247943 : Nat.Prime 247943 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (821, 1)]) (.cons p2 (.cons p151 (.cons p821 .nil))) (by decide +kernel)
private theorem p25786073 : Nat.Prime 25786073 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (247943, 1)]) (.cons p2 (.cons p13 (.cons p247943 .nil))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p25786091 : Nat.Prime 25786091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (4423, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p4423 .nil))))) (by decide +kernel)
private theorem row1268 : Covered 1268 1269 :=
  one (certified_pair (j:=1268) (d:=9) p25786073 p25786091 (by decide +kernel))
private theorem p13451 : Nat.Prime 13451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p107609 : Nat.Prime 107609 :=
  certified_prime (a:=3) (f:=[(2, 3), (13451, 1)]) (.cons p2 (.cons p13451 .nil)) (by decide +kernel)
private theorem p25826161 : Nat.Prime 25826161 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (107609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107609 .nil)))) (by decide +kernel)
private theorem p36791 : Nat.Prime 36791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p283 .nil)))) (by decide +kernel)
private theorem p25827283 : Nat.Prime 25827283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (36791, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p36791 .nil)))) (by decide +kernel)
private theorem row1269 : Covered 1269 1270 :=
  one (certified_pair (j:=1269) (d:=561) p25826161 p25827283 (by decide +kernel))
private theorem p17291 : Nat.Prime 17291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p25867337 : Nat.Prime 25867337 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (17291, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p17291 .nil)))) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p73907 : Nat.Prime 73907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5279, 1)]) (.cons p2 (.cons p7 (.cons p5279 .nil))) (by decide +kernel)
private theorem p25867451 : Nat.Prime 25867451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (73907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73907 .nil)))) (by decide +kernel)
private theorem row1270 : Covered 1270 1271 :=
  one (certified_pair (j:=1270) (d:=57) p25867337 p25867451 (by decide +kernel))
private theorem p25907993 : Nat.Prime 25907993 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (73, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p73 (.cons p109 .nil))))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p25908203 : Nat.Prime 25908203 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (233, 1), (1049, 1)]) (.cons p2 (.cons p53 (.cons p233 (.cons p1049 .nil)))) (by decide +kernel)
private theorem row1271 : Covered 1271 1272 :=
  one (certified_pair (j:=1271) (d:=105) p25907993 p25908203 (by decide +kernel))
private theorem p25948609 : Nat.Prime 25948609 :=
  certified_prime (a:=26) (f:=[(2, 6), (3, 1), (7, 1), (43, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p449 .nil))))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p4324843 : Nat.Prime 4324843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (97, 1), (2477, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p25949059 : Nat.Prime 25949059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4324843, 1)]) (.cons p2 (.cons p3 (.cons p4324843 .nil))) (by decide +kernel)
private theorem row1272 : Covered 1272 1273 :=
  one (certified_pair (j:=1272) (d:=225) p25948609 p25949059 (by decide +kernel))
private theorem p590669 : Nat.Prime 590669 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (307, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p307 .nil)))) (by decide +kernel)
private theorem p25989437 : Nat.Prime 25989437 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (590669, 1)]) (.cons p2 (.cons p11 (.cons p590669 .nil))) (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p25989767 : Nat.Prime 25989767 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (193, 1), (6121, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p6121 .nil)))) (by decide +kernel)
private theorem row1273 : Covered 1273 1274 :=
  one (certified_pair (j:=1273) (d:=165) p25989437 p25989767 (by decide +kernel))
private theorem p42257 : Nat.Prime 42257 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (139, 1)]) (.cons p2 (.cons p19 (.cons p139 .nil))) (by decide +kernel)
private theorem p591599 : Nat.Prime 591599 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (42257, 1)]) (.cons p2 (.cons p7 (.cons p42257 .nil))) (by decide +kernel)
private theorem p26030357 : Nat.Prime 26030357 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (591599, 1)]) (.cons p2 (.cons p11 (.cons p591599 .nil))) (by decide +kernel)
private theorem p26030447 : Nat.Prime 26030447 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (59, 1), (71, 1), (239, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p71 (.cons p239 .nil))))) (by decide +kernel)
private theorem row1274 : Covered 1274 1275 :=
  one (certified_pair (j:=1274) (d:=45) p26030357 p26030447 (by decide +kernel))
private theorem p26071141 : Nat.Prime 26071141 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (293, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p1483 .nil))))) (by decide +kernel)
private theorem p35327 : Nat.Prime 35327 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1039, 1)]) (.cons p2 (.cons p17 (.cons p1039 .nil))) (by decide +kernel)
private theorem p26071327 : Nat.Prime 26071327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (41, 1), (35327, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p35327 .nil)))) (by decide +kernel)
private theorem row1275 : Covered 1275 1276 :=
  one (certified_pair (j:=1275) (d:=93) p26071141 p26071327 (by decide +kernel))
private theorem p134597 : Nat.Prime 134597 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p26111819 : Nat.Prime 26111819 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (134597, 1)]) (.cons p2 (.cons p97 (.cons p134597 .nil))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p3264047 : Nat.Prime 3264047 :=
  certified_prime (a:=5) (f:=[(2, 1), (269, 1), (6067, 1)]) (.cons p2 (.cons p269 (.cons p6067 .nil))) (by decide +kernel)
private theorem p26112377 : Nat.Prime 26112377 :=
  certified_prime (a:=3) (f:=[(2, 3), (3264047, 1)]) (.cons p2 (.cons p3264047 .nil)) (by decide +kernel)
private theorem row1276 : Covered 1276 1277 :=
  one (certified_pair (j:=1276) (d:=279) p26111819 p26112377 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p26152961 : Nat.Prime 26152961 :=
  certified_prime (a:=3) (f:=[(2, 12), (5, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p1277 .nil))) (by decide +kernel)
private theorem p26153027 : Nat.Prime 26153027 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (137, 1), (3079, 1)]) (.cons p2 (.cons p31 (.cons p137 (.cons p3079 .nil)))) (by decide +kernel)
private theorem row1277 : Covered 1277 1278 :=
  one (certified_pair (j:=1277) (d:=33) p26152961 p26153027 (by decide +kernel))
private theorem p26193763 : Nat.Prime 26193763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (449, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 (.cons p463 .nil))))) (by decide +kernel)
private theorem p26194081 : Nat.Prime 26194081 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (11, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem row1278 : Covered 1278 1279 :=
  one (certified_pair (j:=1278) (d:=159) p26193763 p26194081 (by decide +kernel))
private theorem p26234381 : Nat.Prime 26234381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (379, 1), (3461, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p3461 .nil)))) (by decide +kernel)
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1311769 : Nat.Prime 1311769 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (6073, 1)]) (.cons p2 (.cons p3 (.cons p6073 .nil))) (by decide +kernel)
private theorem p13117691 : Nat.Prime 13117691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1311769, 1)]) (.cons p2 (.cons p5 (.cons p1311769 .nil))) (by decide +kernel)
private theorem p26235383 : Nat.Prime 26235383 :=
  certified_prime (a:=5) (f:=[(2, 1), (13117691, 1)]) (.cons p2 (.cons p13117691 .nil)) (by decide +kernel)
private theorem row1279 : Covered 1279 1280 :=
  one (certified_pair (j:=1279) (d:=501) p26234381 p26235383 (by decide +kernel))
private theorem p13757 : Nat.Prime 13757 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (181, 1)]) (.cons p2 (.cons p19 (.cons p181 .nil))) (by decide +kernel)
private theorem p26275871 : Nat.Prime 26275871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (191, 1), (13757, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p13757 .nil)))) (by decide +kernel)
private theorem p26275877 : Nat.Prime 26275877 :=
  certified_prime (a:=5) (f:=[(2, 2), (11, 2), (233, 2)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem row1280 : Covered 1280 1281 :=
  one (certified_pair (j:=1280) (d:=3) p26275871 p26275877 (by decide +kernel))
private theorem p84349 : Nat.Prime 84349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p26316889 : Nat.Prime 26316889 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (13, 1), (84349, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p84349 .nil)))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p56963 : Nat.Prime 56963 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1499, 1)]) (.cons p2 (.cons p19 (.cons p1499 .nil))) (by decide +kernel)
private theorem p26316907 : Nat.Prime 26316907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (56963, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p56963 .nil))))) (by decide +kernel)
private theorem row1281 : Covered 1281 1282 :=
  one (certified_pair (j:=1281) (d:=9) p26316889 p26316907 (by decide +kernel))
private theorem p33619 : Nat.Prime 33619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p431 .nil)))) (by decide +kernel)
private theorem p26357297 : Nat.Prime 26357297 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 2), (33619, 1)]) (.cons p2 (.cons p7 (.cons p33619 .nil))) (by decide +kernel)
private theorem p2635861 : Nat.Prime 2635861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (197, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p223 .nil))))) (by decide +kernel)
private theorem p26358611 : Nat.Prime 26358611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (2635861, 1)]) (.cons p2 (.cons p5 (.cons p2635861 .nil))) (by decide +kernel)
private theorem row1282 : Covered 1282 1283 :=
  one (certified_pair (j:=1282) (d:=657) p26357297 p26358611 (by decide +kernel))
private theorem p1099957 : Nat.Prime 1099957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p641 .nil))))) (by decide +kernel)
private theorem p6599743 : Nat.Prime 6599743 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (1099957, 1)]) (.cons p2 (.cons p3 (.cons p1099957 .nil))) (by decide +kernel)
private theorem p26398973 : Nat.Prime 26398973 :=
  certified_prime (a:=2) (f:=[(2, 2), (6599743, 1)]) (.cons p2 (.cons p6599743 .nil)) (by decide +kernel)
private theorem p2639911 : Nat.Prime 2639911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p967 .nil)))))) (by decide +kernel)
private theorem p26399111 : Nat.Prime 26399111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2639911, 1)]) (.cons p2 (.cons p5 (.cons p2639911 .nil))) (by decide +kernel)
private theorem row1283 : Covered 1283 1284 :=
  one (certified_pair (j:=1283) (d:=69) p26398973 p26399111 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p26440033 : Nat.Prime 26440033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 2), (953, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p953 .nil)))) (by decide +kernel)
private theorem p97927 : Nat.Prime 97927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p859 .nil)))) (by decide +kernel)
private theorem p26440291 : Nat.Prime 26440291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (97927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97927 .nil)))) (by decide +kernel)
private theorem row1284 : Covered 1284 1285 :=
  one (certified_pair (j:=1284) (d:=129) p26440033 p26440291 (by decide +kernel))
private theorem p42989 : Nat.Prime 42989 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (977, 1)]) (.cons p2 (.cons p11 (.cons p977 .nil))) (by decide +kernel)
private theorem p13240613 : Nat.Prime 13240613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (42989, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p42989 .nil)))) (by decide +kernel)
private theorem p26481227 : Nat.Prime 26481227 :=
  certified_prime (a:=2) (f:=[(2, 1), (13240613, 1)]) (.cons p2 (.cons p13240613 .nil)) (by decide +kernel)
private theorem p12037 : Nat.Prime 12037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p26481401 : Nat.Prime 26481401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (12037, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p12037 .nil)))) (by decide +kernel)
private theorem row1285 : Covered 1285 1286 :=
  one (certified_pair (j:=1285) (d:=87) p26481227 p26481401 (by decide +kernel))
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p26522399 : Nat.Prime 26522399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (101, 1), (18757, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p18757 .nil)))) (by decide +kernel)
private theorem p44501 : Nat.Prime 44501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p26522597 : Nat.Prime 26522597 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (44501, 1)]) (.cons p2 (.cons p149 (.cons p44501 .nil))) (by decide +kernel)
private theorem row1286 : Covered 1286 1287 :=
  one (certified_pair (j:=1286) (d:=99) p26522399 p26522597 (by decide +kernel))
private theorem p40993 : Nat.Prime 40993 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2213623 : Nat.Prime 2213623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (40993, 1)]) (.cons p2 (.cons p3 (.cons p40993 .nil))) (by decide +kernel)
private theorem p26563477 : Nat.Prime 26563477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2213623, 1)]) (.cons p2 (.cons p3 (.cons p2213623 .nil))) (by decide +kernel)
private theorem p26563951 : Nat.Prime 26563951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (7, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p937 .nil))))) (by decide +kernel)
private theorem row1287 : Covered 1287 1288 :=
  one (certified_pair (j:=1287) (d:=237) p26563477 p26563951 (by decide +kernel))
private theorem p26604791 : Nat.Prime 26604791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (131, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p131 (.cons p883 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p154681 : Nat.Prime 154681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p26605133 : Nat.Prime 26605133 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (154681, 1)]) (.cons p2 (.cons p43 (.cons p154681 .nil))) (by decide +kernel)
private theorem row1288 : Covered 1288 1289 :=
  one (certified_pair (j:=1288) (d:=171) p26604791 p26605133 (by decide +kernel))
private theorem p951649 : Nat.Prime 951649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (23, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p431 .nil)))) (by decide +kernel)
private theorem p26646173 : Nat.Prime 26646173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (951649, 1)]) (.cons p2 (.cons p7 (.cons p951649 .nil))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p26646311 : Nat.Prime 26646311 :=
  certified_prime (a:=46) (f:=[(2, 1), (5, 1), (17, 1), (41, 1), (3823, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p3823 .nil))))) (by decide +kernel)
private theorem row1289 : Covered 1289 1290 :=
  one (certified_pair (j:=1289) (d:=69) p26646173 p26646311 (by decide +kernel))
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p24439 : Nat.Prime 24439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4073, 1)]) (.cons p2 (.cons p3 (.cons p4073 .nil))) (by decide +kernel)
private theorem p26687389 : Nat.Prime 26687389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (24439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p24439 .nil))))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p26687719 : Nat.Prime 26687719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (89, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p617 .nil)))) (by decide +kernel)
private theorem row1290 : Covered 1290 1291 :=
  one (certified_pair (j:=1290) (d:=165) p26687389 p26687719 (by decide +kernel))
private theorem p26728859 : Nat.Prime 26728859 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (19, 1), (61, 1), (887, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p61 (.cons p887 .nil))))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p26728937 : Nat.Prime 26728937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (157, 1), (1637, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p1637 .nil)))) (by decide +kernel)
private theorem row1291 : Covered 1291 1292 :=
  one (certified_pair (j:=1291) (d:=39) p26728859 p26728937 (by decide +kernel))
private theorem p88643 : Nat.Prime 88643 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p47 .nil)))) (by decide +kernel)
private theorem p26770187 : Nat.Prime 26770187 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (88643, 1)]) (.cons p2 (.cons p151 (.cons p88643 .nil))) (by decide +kernel)
private theorem p21589 : Nat.Prime 21589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p26770361 : Nat.Prime 26770361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (21589, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p21589 .nil)))) (by decide +kernel)
private theorem row1292 : Covered 1292 1293 :=
  one (certified_pair (j:=1292) (d:=87) p26770187 p26770361 (by decide +kernel))
private theorem p26811541 : Nat.Prime 26811541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (41, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p26811823 : Nat.Prime 26811823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (83, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p3167 .nil))))) (by decide +kernel)
private theorem row1293 : Covered 1293 1294 :=
  one (certified_pair (j:=1293) (d:=141) p26811541 p26811823 (by decide +kernel))
private theorem p49727 : Nat.Prime 49727 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 2), (47, 1)]) (.cons p2 (.cons p23 (.cons p47 .nil))) (by decide +kernel)
private theorem p2685259 : Nat.Prime 2685259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (49727, 1)]) (.cons p2 (.cons p3 (.cons p49727 .nil))) (by decide +kernel)
private theorem p26852591 : Nat.Prime 26852591 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (2685259, 1)]) (.cons p2 (.cons p5 (.cons p2685259 .nil))) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p33071 : Nat.Prime 33071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3307, 1)]) (.cons p2 (.cons p5 (.cons p3307 .nil))) (by decide +kernel)
private theorem p26853653 : Nat.Prime 26853653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (33071, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p33071 .nil)))) (by decide +kernel)
private theorem row1294 : Covered 1294 1295 :=
  one (certified_pair (j:=1294) (d:=531) p26852591 p26853653 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p26894141 : Nat.Prime 26894141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (13, 1), (2111, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p2111 .nil))))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p26895047 : Nat.Prime 26895047 :=
  certified_prime (a:=5) (f:=[(2, 1), (1187, 1), (11329, 1)]) (.cons p2 (.cons p1187 (.cons p11329 .nil))) (by decide +kernel)
private theorem row1295 : Covered 1295 1296 :=
  one (certified_pair (j:=1295) (d:=453) p26894141 p26895047 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p32531 : Nat.Prime 32531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3253, 1)]) (.cons p2 (.cons p5 (.cons p3253 .nil))) (by decide +kernel)
private theorem p65063 : Nat.Prime 65063 :=
  certified_prime (a:=5) (f:=[(2, 1), (32531, 1)]) (.cons p2 (.cons p32531 .nil)) (by decide +kernel)
private theorem p26936083 : Nat.Prime 26936083 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (23, 1), (65063, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p65063 .nil)))) (by decide +kernel)
private theorem p80167 : Nat.Prime 80167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p431 .nil)))) (by decide +kernel)
private theorem p26936113 : Nat.Prime 26936113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (80167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p80167 .nil)))) (by decide +kernel)
private theorem row1296 : Covered 1296 1297 :=
  one (certified_pair (j:=1296) (d:=15) p26936083 p26936113 (by decide +kernel))
private theorem p13488809 : Nat.Prime 13488809 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (131, 1), (211, 1)]) (.cons p2 (.cons p61 (.cons p131 (.cons p211 .nil)))) (by decide +kernel)
private theorem p26977619 : Nat.Prime 26977619 :=
  certified_prime (a:=2) (f:=[(2, 1), (13488809, 1)]) (.cons p2 (.cons p13488809 .nil)) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p26977649 : Nat.Prime 26977649 :=
  certified_prime (a:=3) (f:=[(2, 4), (223, 1), (7561, 1)]) (.cons p2 (.cons p223 (.cons p7561 .nil))) (by decide +kernel)
private theorem row1297 : Covered 1297 1298 :=
  one (certified_pair (j:=1297) (d:=15) p26977619 p26977649 (by decide +kernel))
private theorem p587371 : Nat.Prime 587371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2797 .nil))))) (by decide +kernel)
private theorem p27019067 : Nat.Prime 27019067 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (587371, 1)]) (.cons p2 (.cons p23 (.cons p587371 .nil))) (by decide +kernel)
private theorem p22367 : Nat.Prime 22367 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (211, 1)]) (.cons p2 (.cons p53 (.cons p211 .nil))) (by decide +kernel)
private theorem p27019337 : Nat.Prime 27019337 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 1), (22367, 1)]) (.cons p2 (.cons p151 (.cons p22367 .nil))) (by decide +kernel)
private theorem row1298 : Covered 1298 1299 :=
  one (certified_pair (j:=1298) (d:=135) p27019067 p27019337 (by decide +kernel))
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p27060217 : Nat.Prime 27060217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (227, 1), (4967, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p4967 .nil)))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p17827 : Nat.Prime 17827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p27061387 : Nat.Prime 27061387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (17827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p17827 .nil))))) (by decide +kernel)
private theorem row1299 : Covered 1299 1300 :=
  one (certified_pair (j:=1299) (d:=585) p27060217 p27061387 (by decide +kernel))
private theorem p18691 : Nat.Prime 18691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 .nil))))) (by decide +kernel)
private theorem p27101951 : Nat.Prime 27101951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (18691, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p18691 .nil)))) (by decide +kernel)
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p27102917 : Nat.Prime 27102917 :=
  certified_prime (a:=2) (f:=[(2, 2), (1103, 1), (6143, 1)]) (.cons p2 (.cons p1103 (.cons p6143 .nil))) (by decide +kernel)
private theorem row1300 : Covered 1300 1301 :=
  one (certified_pair (j:=1300) (d:=483) p27101951 p27102917 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p67187 : Nat.Prime 67187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4799, 1)]) (.cons p2 (.cons p7 (.cons p4799 .nil))) (by decide +kernel)
private theorem p27143549 : Nat.Prime 27143549 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (67187, 1)]) (.cons p2 (.cons p101 (.cons p67187 .nil))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p27144647 : Nat.Prime 27144647 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (251, 1), (2351, 1)]) (.cons p2 (.cons p23 (.cons p251 (.cons p2351 .nil)))) (by decide +kernel)
private theorem row1301 : Covered 1301 1302 :=
  one (certified_pair (j:=1301) (d:=549) p27143549 p27144647 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p27185071 : Nat.Prime 27185071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (7489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p7489 .nil))))) (by decide +kernel)
private theorem p11987 : Nat.Prime 11987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p13 (.cons p461 .nil))) (by decide +kernel)
private theorem p27186517 : Nat.Prime 27186517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (11987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11987 .nil)))) (by decide +kernel)
private theorem row1302 : Covered 1302 1303 :=
  one (certified_pair (j:=1302) (d:=723) p27185071 p27186517 (by decide +kernel))
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p11279 : Nat.Prime 11279 :=
  certified_prime (a:=7) (f:=[(2, 1), (5639, 1)]) (.cons p2 (.cons p5639 .nil)) (by decide +kernel)
private theorem p27227507 : Nat.Prime 27227507 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (71, 1), (11279, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p11279 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p34729 : Nat.Prime 34729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p1447 .nil))) (by decide +kernel)
private theorem p27227537 : Nat.Prime 27227537 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (34729, 1)]) (.cons p2 (.cons p7 (.cons p34729 .nil))) (by decide +kernel)
private theorem row1303 : Covered 1303 1304 :=
  one (certified_pair (j:=1303) (d:=15) p27227507 p27227537 (by decide +kernel))
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p27269087 : Nat.Prime 27269087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (149, 1), (7039, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p7039 .nil)))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p524413 : Nat.Prime 524413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2081 .nil)))) (by decide +kernel)
private theorem p27269477 : Nat.Prime 27269477 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (524413, 1)]) (.cons p2 (.cons p13 (.cons p524413 .nil))) (by decide +kernel)
private theorem row1304 : Covered 1304 1305 :=
  one (certified_pair (j:=1304) (d:=195) p27269087 p27269477 (by decide +kernel))
private theorem p910369 : Nat.Prime 910369 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (29, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p109 .nil)))) (by decide +kernel)
private theorem p27311071 : Nat.Prime 27311071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (910369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p910369 .nil)))) (by decide +kernel)
private theorem p27311077 : Nat.Prime 27311077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 2), (67, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem row1305 : Covered 1305 1306 :=
  one (certified_pair (j:=1305) (d:=3) p27311071 p27311077 (by decide +kernel))
private theorem p244219 : Nat.Prime 244219 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p101 .nil))))) (by decide +kernel)
private theorem p27352529 : Nat.Prime 27352529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (244219, 1)]) (.cons p2 (.cons p7 (.cons p244219 .nil))) (by decide +kernel)
private theorem p127819 : Nat.Prime 127819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p27353267 : Nat.Prime 27353267 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (127819, 1)]) (.cons p2 (.cons p107 (.cons p127819 .nil))) (by decide +kernel)
private theorem row1306 : Covered 1306 1307 :=
  one (certified_pair (j:=1306) (d:=369) p27352529 p27353267 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p94463 : Nat.Prime 94463 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (647, 1)]) (.cons p2 (.cons p73 (.cons p647 .nil))) (by decide +kernel)
private theorem p27394271 : Nat.Prime 27394271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (94463, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p94463 .nil)))) (by decide +kernel)
private theorem p622619 : Nat.Prime 622619 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (1613, 1)]) (.cons p2 (.cons p193 (.cons p1613 .nil))) (by decide +kernel)
private theorem p27395237 : Nat.Prime 27395237 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (622619, 1)]) (.cons p2 (.cons p11 (.cons p622619 .nil))) (by decide +kernel)
private theorem row1307 : Covered 1307 1308 :=
  one (certified_pair (j:=1307) (d:=483) p27394271 p27395237 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p27436531 : Nat.Prime 27436531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (71, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 (.cons p1171 .nil)))))) (by decide +kernel)
private theorem p27436753 : Nat.Prime 27436753 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 1), (43, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p211 .nil))))) (by decide +kernel)
private theorem row1308 : Covered 1308 1309 :=
  one (certified_pair (j:=1308) (d:=111) p27436531 p27436753 (by decide +kernel))
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p10667 : Nat.Prime 10667 :=
  certified_prime (a:=2) (f:=[(2, 1), (5333, 1)]) (.cons p2 (.cons p5333 .nil)) (by decide +kernel)
private theorem p27478193 : Nat.Prime 27478193 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (23, 1), (10667, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p10667 .nil)))) (by decide +kernel)
private theorem p7919 : Nat.Prime 7919 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p37 (.cons p107 .nil))) (by decide +kernel)
private theorem p27478931 : Nat.Prime 27478931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (347, 1), (7919, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p7919 .nil)))) (by decide +kernel)
private theorem row1309 : Covered 1309 1310 :=
  one (certified_pair (j:=1309) (d:=369) p27478193 p27478931 (by decide +kernel))
private theorem p27520109 : Nat.Prime 27520109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (199, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p199 (.cons p449 .nil))))) (by decide +kernel)
private theorem p1720057 : Nat.Prime 1720057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (37, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p149 .nil))))) (by decide +kernel)
private theorem p6880229 : Nat.Prime 6880229 :=
  certified_prime (a:=2) (f:=[(2, 2), (1720057, 1)]) (.cons p2 (.cons p1720057 .nil)) (by decide +kernel)
private theorem p13760459 : Nat.Prime 13760459 :=
  certified_prime (a:=2) (f:=[(2, 1), (6880229, 1)]) (.cons p2 (.cons p6880229 .nil)) (by decide +kernel)
private theorem p27520919 : Nat.Prime 27520919 :=
  certified_prime (a:=17) (f:=[(2, 1), (13760459, 1)]) (.cons p2 (.cons p13760459 .nil)) (by decide +kernel)
private theorem row1310 : Covered 1310 1311 :=
  one (certified_pair (j:=1310) (d:=405) p27520109 p27520919 (by decide +kernel))
private theorem p4593707 : Nat.Prime 4593707 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (19, 1), (547, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p19 (.cons p547 .nil))))) (by decide +kernel)
private theorem p27562243 : Nat.Prime 27562243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4593707, 1)]) (.cons p2 (.cons p3 (.cons p4593707 .nil))) (by decide +kernel)
private theorem p27562753 : Nat.Prime 27562753 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 2), (7, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1709 .nil)))) (by decide +kernel)
private theorem row1311 : Covered 1311 1312 :=
  one (certified_pair (j:=1311) (d:=255) p27562243 p27562753 (by decide +kernel))
private theorem p27603977 : Nat.Prime 27603977 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (233, 1), (251, 1)]) (.cons p2 (.cons p59 (.cons p233 (.cons p251 .nil)))) (by decide +kernel)
private theorem p27605051 : Nat.Prime 27605051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (53, 1), (947, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p947 .nil))))) (by decide +kernel)
private theorem row1312 : Covered 1312 1313 :=
  one (certified_pair (j:=1312) (d:=537) p27603977 p27605051 (by decide +kernel))
private theorem p27646331 : Nat.Prime 27646331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (227, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p227 (.cons p641 .nil))))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p27646793 : Nat.Prime 27646793 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1), (2719, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p2719 .nil)))) (by decide +kernel)
private theorem row1313 : Covered 1313 1314 :=
  one (certified_pair (j:=1313) (d:=231) p27646331 p27646793 (by decide +kernel))
private theorem p31393 : Nat.Prime 31393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p27688627 : Nat.Prime 27688627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (31393, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31393 .nil)))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p27688657 : Nat.Prime 27688657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (181, 1), (3187, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p3187 .nil)))) (by decide +kernel)
private theorem row1314 : Covered 1314 1315 :=
  one (certified_pair (j:=1314) (d:=15) p27688627 p27688657 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p27730667 : Nat.Prime 27730667 :=
  certified_prime (a:=2) (f:=[(2, 1), (1787, 1), (7759, 1)]) (.cons p2 (.cons p1787 (.cons p7759 .nil))) (by decide +kernel)
private theorem p27730841 : Nat.Prime 27730841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (761, 1), (911, 1)]) (.cons p2 (.cons p5 (.cons p761 (.cons p911 .nil)))) (by decide +kernel)
private theorem row1315 : Covered 1315 1316 :=
  one (certified_pair (j:=1315) (d:=87) p27730667 p27730841 (by decide +kernel))
private theorem p216973 : Nat.Prime 216973 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3471569 : Nat.Prime 3471569 :=
  certified_prime (a:=3) (f:=[(2, 4), (216973, 1)]) (.cons p2 (.cons p216973 .nil)) (by decide +kernel)
private theorem p27772553 : Nat.Prime 27772553 :=
  certified_prime (a:=3) (f:=[(2, 3), (3471569, 1)]) (.cons p2 (.cons p3471569 .nil)) (by decide +kernel)
private theorem p27773243 : Nat.Prime 27773243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (67, 1), (1021, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p67 (.cons p1021 .nil))))) (by decide +kernel)
private theorem row1316 : Covered 1316 1317 :=
  one (certified_pair (j:=1316) (d:=345) p27772553 p27773243 (by decide +kernel))
private theorem p27815017 : Nat.Prime 27815017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (431, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p2689 .nil)))) (by decide +kernel)
private theorem p14717 : Nat.Prime 14717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (283, 1)]) (.cons p2 (.cons p13 (.cons p283 .nil))) (by decide +kernel)
private theorem p27815131 : Nat.Prime 27815131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (14717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p14717 .nil))))) (by decide +kernel)
private theorem row1317 : Covered 1317 1318 :=
  one (certified_pair (j:=1317) (d:=57) p27815017 p27815131 (by decide +kernel))
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p20789 : Nat.Prime 20789 :=
  certified_prime (a:=2) (f:=[(2, 2), (5197, 1)]) (.cons p2 (.cons p5197 .nil)) (by decide +kernel)
private theorem p27857261 : Nat.Prime 27857261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (20789, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p20789 .nil)))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p1266241 : Nat.Prime 1266241 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 1), (5, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p27857303 : Nat.Prime 27857303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1266241, 1)]) (.cons p2 (.cons p11 (.cons p1266241 .nil))) (by decide +kernel)
private theorem row1318 : Covered 1318 1319 :=
  one (certified_pair (j:=1318) (d:=21) p27857261 p27857303 (by decide +kernel))
private theorem p27899441 : Nat.Prime 27899441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (277, 1), (1259, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p28411 : Nat.Prime 28411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p947 .nil)))) (by decide +kernel)
private theorem p27899603 : Nat.Prime 27899603 :=
  certified_prime (a:=2) (f:=[(2, 1), (491, 1), (28411, 1)]) (.cons p2 (.cons p491 (.cons p28411 .nil))) (by decide +kernel)
private theorem row1319 : Covered 1319 1320 :=
  one (certified_pair (j:=1319) (d:=81) p27899441 p27899603 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p27941731 : Nat.Prime 27941731 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (431, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p431 (.cons p2161 .nil))))) (by decide +kernel)
private theorem p27941857 : Nat.Prime 27941857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (19, 1), (15319, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p15319 .nil)))) (by decide +kernel)
private theorem row1320 : Covered 1320 1321 :=
  one (certified_pair (j:=1320) (d:=63) p27941731 p27941857 (by decide +kernel))
private theorem p6995977 : Nat.Prime 6995977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p1319 .nil))))) (by decide +kernel)
private theorem p27983909 : Nat.Prime 27983909 :=
  certified_prime (a:=2) (f:=[(2, 2), (6995977, 1)]) (.cons p2 (.cons p6995977 .nil)) (by decide +kernel)
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p27984287 : Nat.Prime 27984287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (149, 1), (8537, 1)]) (.cons p2 (.cons p11 (.cons p149 (.cons p8537 .nil)))) (by decide +kernel)
private theorem row1321 : Covered 1321 1322 :=
  one (certified_pair (j:=1321) (d:=189) p27983909 p27984287 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p28026281 : Nat.Prime 28026281 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (491, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p491 (.cons p1427 .nil)))) (by decide +kernel)
private theorem p69031 : Nat.Prime 69031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p28026587 : Nat.Prime 28026587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (69031, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p69031 .nil)))) (by decide +kernel)
private theorem row1322 : Covered 1322 1323 :=
  one (certified_pair (j:=1322) (d:=153) p28026281 p28026587 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p28068583 : Nat.Prime 28068583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (983, 1), (4759, 1)]) (.cons p2 (.cons p3 (.cons p983 (.cons p4759 .nil)))) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p22277 : Nat.Prime 22277 :=
  certified_prime (a:=2) (f:=[(2, 2), (5569, 1)]) (.cons p2 (.cons p5569 .nil)) (by decide +kernel)
private theorem p28069021 : Nat.Prime 28069021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (22277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p22277 .nil))))) (by decide +kernel)
private theorem row1323 : Covered 1323 1324 :=
  one (certified_pair (j:=1323) (d:=219) p28068583 p28069021 (by decide +kernel))
private theorem p28111133 : Nat.Prime 28111133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (73, 1), (809, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p73 (.cons p809 .nil))))) (by decide +kernel)
private theorem p28111271 : Nat.Prime 28111271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (83, 1), (3079, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p3079 .nil))))) (by decide +kernel)
private theorem row1324 : Covered 1324 1325 :=
  one (certified_pair (j:=1324) (d:=69) p28111133 p28111271 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p28153529 : Nat.Prime 28153529 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (167, 1), (1621, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p238591 : Nat.Prime 238591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p241 .nil))))) (by decide +kernel)
private theorem p28153739 : Nat.Prime 28153739 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (238591, 1)]) (.cons p2 (.cons p59 (.cons p238591 .nil))) (by decide +kernel)
private theorem row1325 : Covered 1325 1326 :=
  one (certified_pair (j:=1325) (d:=105) p28153529 p28153739 (by decide +kernel))
private theorem p11351 : Nat.Prime 11351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (227, 1)]) (.cons p2 (.cons p5 (.cons p227 .nil))) (by decide +kernel)
private theorem p204319 : Nat.Prime 204319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11351, 1)]) (.cons p2 (.cons p3 (.cons p11351 .nil))) (by decide +kernel)
private theorem p28196023 : Nat.Prime 28196023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (204319, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p204319 .nil)))) (by decide +kernel)
private theorem p391613 : Nat.Prime 391613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (17, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p443 .nil)))) (by decide +kernel)
private theorem p783227 : Nat.Prime 783227 :=
  certified_prime (a:=2) (f:=[(2, 1), (391613, 1)]) (.cons p2 (.cons p391613 .nil)) (by decide +kernel)
private theorem p28196173 : Nat.Prime 28196173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (783227, 1)]) (.cons p2 (.cons p3 (.cons p783227 .nil))) (by decide +kernel)
private theorem row1326 : Covered 1326 1327 :=
  one (certified_pair (j:=1326) (d:=75) p28196023 p28196173 (by decide +kernel))
private theorem p28238591 : Nat.Prime 28238591 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (73, 1), (101, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p101 (.cons p383 .nil))))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p28238597 : Nat.Prime 28238597 :=
  certified_prime (a:=2) (f:=[(2, 2), (2657, 2)]) (.cons p2 (.cons p2657 .nil)) (by decide +kernel)
private theorem row1327 : Covered 1327 1328 :=
  one (certified_pair (j:=1327) (d:=3) p28238591 p28238597 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p7727 : Nat.Prime 7727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3863, 1)]) (.cons p2 (.cons p3863 .nil)) (by decide +kernel)
private theorem p2828083 : Nat.Prime 2828083 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (61, 1), (7727, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p7727 .nil)))) (by decide +kernel)
private theorem p28280831 : Nat.Prime 28280831 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (2828083, 1)]) (.cons p2 (.cons p5 (.cons p2828083 .nil))) (by decide +kernel)
private theorem p147299 : Nat.Prime 147299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1567, 1)]) (.cons p2 (.cons p47 (.cons p1567 .nil))) (by decide +kernel)
private theorem p7070353 : Nat.Prime 7070353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (147299, 1)]) (.cons p2 (.cons p3 (.cons p147299 .nil))) (by decide +kernel)
private theorem p28281413 : Nat.Prime 28281413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7070353, 1)]) (.cons p2 (.cons p7070353 .nil)) (by decide +kernel)
private theorem row1328 : Covered 1328 1329 :=
  one (certified_pair (j:=1328) (d:=291) p28280831 p28281413 (by decide +kernel))
private theorem p28323637 : Nat.Prime 28323637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (229, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p229 (.cons p937 .nil))))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p4720621 : Nat.Prime 4720621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (2713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2713 .nil))))) (by decide +kernel)
private theorem p28323727 : Nat.Prime 28323727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4720621, 1)]) (.cons p2 (.cons p3 (.cons p4720621 .nil))) (by decide +kernel)
private theorem row1329 : Covered 1329 1330 :=
  one (certified_pair (j:=1329) (d:=45) p28323637 p28323727 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p23099 : Nat.Prime 23099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11549, 1)]) (.cons p2 (.cons p11549 .nil)) (by decide +kernel)
private theorem p46199 : Nat.Prime 46199 :=
  certified_prime (a:=17) (f:=[(2, 1), (23099, 1)]) (.cons p2 (.cons p23099 .nil)) (by decide +kernel)
private theorem p28366187 : Nat.Prime 28366187 :=
  certified_prime (a:=2) (f:=[(2, 1), (307, 1), (46199, 1)]) (.cons p2 (.cons p307 (.cons p46199 .nil))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p28366361 : Nat.Prime 28366361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (23, 1), (2803, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p2803 .nil))))) (by decide +kernel)
private theorem row1330 : Covered 1330 1331 :=
  one (certified_pair (j:=1330) (d:=87) p28366187 p28366361 (by decide +kernel))
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p28408379 : Nat.Prime 28408379 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (71, 1), (5407, 1)]) (.cons p2 (.cons p37 (.cons p71 (.cons p5407 .nil)))) (by decide +kernel)
private theorem p28409417 : Nat.Prime 28409417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (23, 2), (137, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem row1331 : Covered 1331 1332 :=
  one (certified_pair (j:=1331) (d:=519) p28408379 p28409417 (by decide +kernel))
private theorem p2370943 : Nat.Prime 2370943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (31, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p607 .nil))))) (by decide +kernel)
private theorem p28451317 : Nat.Prime 28451317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2370943, 1)]) (.cons p2 (.cons p3 (.cons p2370943 .nil))) (by decide +kernel)
private theorem p28451791 : Nat.Prime 28451791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (167, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p631 .nil))))) (by decide +kernel)
private theorem row1332 : Covered 1332 1333 :=
  one (certified_pair (j:=1332) (d:=237) p28451317 p28451791 (by decide +kernel))
private theorem p23279 : Nat.Prime 23279 :=
  certified_prime (a:=7) (f:=[(2, 1), (103, 1), (113, 1)]) (.cons p2 (.cons p103 (.cons p113 .nil))) (by decide +kernel)
private theorem p46559 : Nat.Prime 46559 :=
  certified_prime (a:=7) (f:=[(2, 1), (23279, 1)]) (.cons p2 (.cons p23279 .nil)) (by decide +kernel)
private theorem p838063 : Nat.Prime 838063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (46559, 1)]) (.cons p2 (.cons p3 (.cons p46559 .nil))) (by decide +kernel)
private theorem p28494143 : Nat.Prime 28494143 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (838063, 1)]) (.cons p2 (.cons p17 (.cons p838063 .nil))) (by decide +kernel)
private theorem p20353 : Nat.Prime 20353 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p203531 : Nat.Prime 203531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (20353, 1)]) (.cons p2 (.cons p5 (.cons p20353 .nil))) (by decide +kernel)
private theorem p28494341 : Nat.Prime 28494341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (203531, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p203531 .nil)))) (by decide +kernel)
private theorem row1333 : Covered 1333 1334 :=
  one (certified_pair (j:=1333) (d:=99) p28494143 p28494341 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p14268461 : Nat.Prime 14268461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (491, 1), (1453, 1)]) (.cons p2 (.cons p5 (.cons p491 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p28536923 : Nat.Prime 28536923 :=
  certified_prime (a:=2) (f:=[(2, 1), (14268461, 1)]) (.cons p2 (.cons p14268461 .nil)) (by decide +kernel)
private theorem p28537 : Nat.Prime 28537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p28537001 : Nat.Prime 28537001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (28537, 1)]) (.cons p2 (.cons p5 (.cons p28537 .nil))) (by decide +kernel)
private theorem row1334 : Covered 1334 1335 :=
  one (certified_pair (j:=1334) (d:=39) p28536923 p28537001 (by decide +kernel))
private theorem p14747 : Nat.Prime 14747 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (101, 1)]) (.cons p2 (.cons p73 (.cons p101 .nil))) (by decide +kernel)
private theorem p28579687 : Nat.Prime 28579687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (14747, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p14747 .nil))))) (by decide +kernel)
private theorem p28579741 : Nat.Prime 28579741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (9721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9721 .nil))))) (by decide +kernel)
private theorem row1335 : Covered 1335 1336 :=
  one (certified_pair (j:=1335) (d:=27) p28579687 p28579741 (by decide +kernel))
private theorem p349051 : Nat.Prime 349051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p179 .nil))))) (by decide +kernel)
private theorem p28622183 : Nat.Prime 28622183 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (349051, 1)]) (.cons p2 (.cons p41 (.cons p349051 .nil))) (by decide +kernel)
private theorem p19031 : Nat.Prime 19031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p173 .nil)))) (by decide +kernel)
private theorem p152249 : Nat.Prime 152249 :=
  certified_prime (a:=3) (f:=[(2, 3), (19031, 1)]) (.cons p2 (.cons p19031 .nil)) (by decide +kernel)
private theorem p28622813 : Nat.Prime 28622813 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (152249, 1)]) (.cons p2 (.cons p47 (.cons p152249 .nil))) (by decide +kernel)
private theorem row1336 : Covered 1336 1337 :=
  one (certified_pair (j:=1336) (d:=315) p28622183 p28622813 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p14332613 : Nat.Prime 14332613 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (29, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p929 .nil))))) (by decide +kernel)
private theorem p28665227 : Nat.Prime 28665227 :=
  certified_prime (a:=2) (f:=[(2, 1), (14332613, 1)]) (.cons p2 (.cons p14332613 .nil)) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p28665401 : Nat.Prime 28665401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (8431, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p8431 .nil)))) (by decide +kernel)
private theorem row1337 : Covered 1337 1338 :=
  one (certified_pair (j:=1337) (d:=87) p28665227 p28665401 (by decide +kernel))
private theorem p119617 : Nat.Prime 119617 :=
  certified_prime (a:=15) (f:=[(2, 6), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p28708081 : Nat.Prime 28708081 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (119617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p119617 .nil)))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p28708243 : Nat.Prime 28708243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1151, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p1151 (.cons p4157 .nil)))) (by decide +kernel)
private theorem row1338 : Covered 1338 1339 :=
  one (certified_pair (j:=1338) (d:=81) p28708081 p28708243 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p28750913 : Nat.Prime 28750913 :=
  certified_prime (a:=3) (f:=[(2, 6), (227, 1), (1979, 1)]) (.cons p2 (.cons p227 (.cons p1979 .nil))) (by decide +kernel)
private theorem p13691 : Nat.Prime 13691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 2)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p410731 : Nat.Prime 410731 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (13691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13691 .nil)))) (by decide +kernel)
private theorem p28751171 : Nat.Prime 28751171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (410731, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p410731 .nil)))) (by decide +kernel)
private theorem row1339 : Covered 1339 1340 :=
  one (certified_pair (j:=1339) (d:=129) p28750913 p28751171 (by decide +kernel))
private theorem p163601 : Nat.Prime 163601 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p28793777 : Nat.Prime 28793777 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (163601, 1)]) (.cons p2 (.cons p11 (.cons p163601 .nil))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p28794131 : Nat.Prime 28794131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (509, 1), (5657, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p5657 .nil)))) (by decide +kernel)
private theorem row1340 : Covered 1340 1341 :=
  one (certified_pair (j:=1340) (d:=177) p28793777 p28794131 (by decide +kernel))
private theorem p117223 : Nat.Prime 117223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p28836859 : Nat.Prime 28836859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (117223, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p117223 .nil)))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p28836937 : Nat.Prime 28836937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (97, 1), (4129, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p4129 .nil)))) (by decide +kernel)
private theorem row1341 : Covered 1341 1342 :=
  one (certified_pair (j:=1341) (d:=39) p28836859 p28836937 (by decide +kernel))
private theorem p13127 : Nat.Prime 13127 :=
  certified_prime (a:=5) (f:=[(2, 1), (6563, 1)]) (.cons p2 (.cons p6563 .nil)) (by decide +kernel)
private theorem p262541 : Nat.Prime 262541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13127, 1)]) (.cons p2 (.cons p5 (.cons p13127 .nil))) (by decide +kernel)
private theorem p28879511 : Nat.Prime 28879511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (262541, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p262541 .nil)))) (by decide +kernel)
private theorem p28880237 : Nat.Prime 28880237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (41, 1), (2287, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p2287 .nil))))) (by decide +kernel)
private theorem row1342 : Covered 1342 1343 :=
  one (certified_pair (j:=1342) (d:=363) p28879511 p28880237 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p28922741 : Nat.Prime 28922741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (11, 1), (2683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p2683 .nil))))) (by decide +kernel)
private theorem p28923023 : Nat.Prime 28923023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3307, 1), (4373, 1)]) (.cons p2 (.cons p3307 (.cons p4373 .nil))) (by decide +kernel)
private theorem row1343 : Covered 1343 1344 :=
  one (certified_pair (j:=1343) (d:=141) p28922741 p28923023 (by decide +kernel))
private theorem p28965733 : Nat.Prime 28965733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (863, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p863 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p14411 : Nat.Prime 14411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p28966111 : Nat.Prime 28966111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (14411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p14411 .nil))))) (by decide +kernel)
private theorem row1344 : Covered 1344 1345 :=
  one (certified_pair (j:=1344) (d:=189) p28965733 p28966111 (by decide +kernel))
private theorem p44221 : Nat.Prime 44221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p14504489 : Nat.Prime 14504489 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (44221, 1)]) (.cons p2 (.cons p41 (.cons p44221 .nil))) (by decide +kernel)
private theorem p29008979 : Nat.Prime 29008979 :=
  certified_prime (a:=2) (f:=[(2, 1), (14504489, 1)]) (.cons p2 (.cons p14504489 .nil)) (by decide +kernel)
private theorem p259009 : Nat.Prime 259009 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p29009009 : Nat.Prime 29009009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (259009, 1)]) (.cons p2 (.cons p7 (.cons p259009 .nil))) (by decide +kernel)
private theorem row1345 : Covered 1345 1346 :=
  one (certified_pair (j:=1345) (d:=15) p29008979 p29009009 (by decide +kernel))
private theorem p15131 : Nat.Prime 15131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p90787 : Nat.Prime 90787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15131, 1)]) (.cons p2 (.cons p3 (.cons p15131 .nil))) (by decide +kernel)
private theorem p907871 : Nat.Prime 907871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (90787, 1)]) (.cons p2 (.cons p5 (.cons p90787 .nil))) (by decide +kernel)
private theorem p29051873 : Nat.Prime 29051873 :=
  certified_prime (a:=3) (f:=[(2, 5), (907871, 1)]) (.cons p2 (.cons p907871 .nil)) (by decide +kernel)
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p29052323 : Nat.Prime 29052323 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (167, 1), (6691, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p6691 .nil)))) (by decide +kernel)
private theorem row1346 : Covered 1346 1347 :=
  one (certified_pair (j:=1346) (d:=225) p29051873 p29052323 (by decide +kernel))
private theorem p202049 : Nat.Prime 202049 :=
  certified_prime (a:=6) (f:=[(2, 6), (7, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p29095057 : Nat.Prime 29095057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (202049, 1)]) (.cons p2 (.cons p3 (.cons p202049 .nil))) (by decide +kernel)
private theorem p29095411 : Nat.Prime 29095411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (53, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 (.cons p631 .nil)))))) (by decide +kernel)
private theorem row1347 : Covered 1347 1348 :=
  one (certified_pair (j:=1347) (d:=177) p29095057 p29095411 (by decide +kernel))
private theorem p69709 : Nat.Prime 69709 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p157 .nil)))) (by decide +kernel)
private theorem p29138363 : Nat.Prime 29138363 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (69709, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p69709 .nil)))) (by decide +kernel)
private theorem p29138441 : Nat.Prime 29138441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (149, 1), (4889, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p4889 .nil)))) (by decide +kernel)
private theorem row1348 : Covered 1348 1349 :=
  one (certified_pair (j:=1348) (d:=39) p29138363 p29138441 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p29181437 : Nat.Prime 29181437 :=
  certified_prime (a:=2) (f:=[(2, 2), (2399, 1), (3041, 1)]) (.cons p2 (.cons p2399 (.cons p3041 .nil))) (by decide +kernel)
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p14590883 : Nat.Prime 14590883 :=
  certified_prime (a:=2) (f:=[(2, 1), (1291, 1), (5651, 1)]) (.cons p2 (.cons p1291 (.cons p5651 .nil))) (by decide +kernel)
private theorem p29181767 : Nat.Prime 29181767 :=
  certified_prime (a:=5) (f:=[(2, 1), (14590883, 1)]) (.cons p2 (.cons p14590883 .nil)) (by decide +kernel)
private theorem row1349 : Covered 1349 1350 :=
  one (certified_pair (j:=1349) (d:=165) p29181437 p29181767 (by decide +kernel))
private theorem p24851 : Nat.Prime 24851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p29224777 : Nat.Prime 29224777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (24851, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24851 .nil)))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p29224891 : Nat.Prime 29224891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (173, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p1877 .nil))))) (by decide +kernel)
private theorem row1350 : Covered 1350 1351 :=
  one (certified_pair (j:=1350) (d:=57) p29224777 p29224891 (by decide +kernel))
private theorem p29268077 : Nat.Prime 29268077 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (191, 1), (1321, 1)]) (.cons p2 (.cons p29 (.cons p191 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p29268119 : Nat.Prime 29268119 :=
  certified_prime (a:=22) (f:=[(2, 1), (11, 1), (17, 1), (139, 1), (563, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p139 (.cons p563 .nil))))) (by decide +kernel)
private theorem row1351 : Covered 1351 1352 :=
  one (certified_pair (j:=1351) (d:=21) p29268077 p29268119 (by decide +kernel))
private theorem p71143 : Nat.Prime 71143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (71, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p167 .nil)))) (by decide +kernel)
private theorem p29310917 : Nat.Prime 29310917 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (71143, 1)]) (.cons p2 (.cons p103 (.cons p71143 .nil))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p22039 : Nat.Prime 22039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p3673 .nil))) (by decide +kernel)
private theorem p29311871 : Nat.Prime 29311871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (22039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p22039 .nil))))) (by decide +kernel)
private theorem row1352 : Covered 1352 1353 :=
  one (certified_pair (j:=1352) (d:=477) p29310917 p29311871 (by decide +kernel))
private theorem p29354617 : Nat.Prime 29354617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3673 .nil)))) (by decide +kernel)
private theorem p4892471 : Nat.Prime 4892471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (11, 1), (79, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p563 .nil))))) (by decide +kernel)
private theorem p29354827 : Nat.Prime 29354827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4892471, 1)]) (.cons p2 (.cons p3 (.cons p4892471 .nil))) (by decide +kernel)
private theorem row1353 : Covered 1353 1354 :=
  one (certified_pair (j:=1353) (d:=105) p29354617 p29354827 (by decide +kernel))
private theorem p14699021 : Nat.Prime 14699021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (53, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p283 .nil))))) (by decide +kernel)
private theorem p29398043 : Nat.Prime 29398043 :=
  certified_prime (a:=2) (f:=[(2, 1), (14699021, 1)]) (.cons p2 (.cons p14699021 .nil)) (by decide +kernel)
private theorem p734953 : Nat.Prime 734953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p271 .nil)))) (by decide +kernel)
private theorem p29398121 : Nat.Prime 29398121 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (734953, 1)]) (.cons p2 (.cons p5 (.cons p734953 .nil))) (by decide +kernel)
private theorem row1354 : Covered 1354 1355 :=
  one (certified_pair (j:=1354) (d:=39) p29398043 p29398121 (by decide +kernel))
private theorem p29441201 : Nat.Prime 29441201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (89, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p827 .nil)))) (by decide +kernel)
private theorem p1840109 : Nat.Prime 1840109 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 2), (547, 1)]) (.cons p2 (.cons p29 (.cons p547 .nil))) (by decide +kernel)
private theorem p14720873 : Nat.Prime 14720873 :=
  certified_prime (a:=3) (f:=[(2, 3), (1840109, 1)]) (.cons p2 (.cons p1840109 .nil)) (by decide +kernel)
private theorem p29441747 : Nat.Prime 29441747 :=
  certified_prime (a:=2) (f:=[(2, 1), (14720873, 1)]) (.cons p2 (.cons p14720873 .nil)) (by decide +kernel)
private theorem row1355 : Covered 1355 1356 :=
  one (certified_pair (j:=1355) (d:=273) p29441201 p29441747 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p29484853 : Nat.Prime 29484853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (14713, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p14713 .nil)))) (by decide +kernel)
private theorem p213659 : Nat.Prime 213659 :=
  certified_prime (a:=2) (f:=[(2, 1), (317, 1), (337, 1)]) (.cons p2 (.cons p317 (.cons p337 .nil))) (by decide +kernel)
private theorem p29484943 : Nat.Prime 29484943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (213659, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p213659 .nil)))) (by decide +kernel)
private theorem row1356 : Covered 1356 1357 :=
  one (certified_pair (j:=1356) (d:=45) p29484853 p29484943 (by decide +kernel))
private theorem p22961 : Nat.Prime 22961 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p29527847 : Nat.Prime 29527847 :=
  certified_prime (a:=5) (f:=[(2, 1), (643, 1), (22961, 1)]) (.cons p2 (.cons p643 (.cons p22961 .nil))) (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p29528861 : Nat.Prime 29528861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (397, 1), (3719, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p3719 .nil)))) (by decide +kernel)
private theorem row1357 : Covered 1357 1358 :=
  one (certified_pair (j:=1357) (d:=507) p29527847 p29528861 (by decide +kernel))
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p924101 : Nat.Prime 924101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (9241, 1)]) (.cons p2 (.cons p5 (.cons p9241 .nil))) (by decide +kernel)
private theorem p29571233 : Nat.Prime 29571233 :=
  certified_prime (a:=3) (f:=[(2, 5), (924101, 1)]) (.cons p2 (.cons p924101 .nil)) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p19079 : Nat.Prime 19079 :=
  certified_prime (a:=7) (f:=[(2, 1), (9539, 1)]) (.cons p2 (.cons p9539 .nil)) (by decide +kernel)
private theorem p29572451 : Nat.Prime 29572451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (31, 1), (19079, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p19079 .nil)))) (by decide +kernel)
private theorem row1358 : Covered 1358 1359 :=
  one (certified_pair (j:=1358) (d:=609) p29571233 p29572451 (by decide +kernel))
private theorem p259783 : Nat.Prime 259783 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (29, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p29615263 : Nat.Prime 29615263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (259783, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p259783 .nil)))) (by decide +kernel)
private theorem p29615461 : Nat.Prime 29615461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (107, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p107 (.cons p659 .nil)))))) (by decide +kernel)
private theorem row1359 : Covered 1359 1360 :=
  one (certified_pair (j:=1359) (d:=99) p29615263 p29615461 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p2965891 : Nat.Prime 2965891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p907 .nil))))) (by decide +kernel)
private theorem p29658911 : Nat.Prime 29658911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2965891, 1)]) (.cons p2 (.cons p5 (.cons p2965891 .nil))) (by decide +kernel)
private theorem p29658917 : Nat.Prime 29658917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (389, 2)]) (.cons p2 (.cons p7 (.cons p389 .nil))) (by decide +kernel)
private theorem row1360 : Covered 1360 1361 :=
  one (certified_pair (j:=1360) (d:=3) p29658911 p29658917 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p11083 : Nat.Prime 11083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p7425611 : Nat.Prime 7425611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (67, 1), (11083, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p11083 .nil)))) (by decide +kernel)
private theorem p14851223 : Nat.Prime 14851223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7425611, 1)]) (.cons p2 (.cons p7425611 .nil)) (by decide +kernel)
private theorem p29702447 : Nat.Prime 29702447 :=
  certified_prime (a:=5) (f:=[(2, 1), (14851223, 1)]) (.cons p2 (.cons p14851223 .nil)) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p29702549 : Nat.Prime 29702549 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (283, 1), (1381, 1)]) (.cons p2 (.cons p19 (.cons p283 (.cons p1381 .nil)))) (by decide +kernel)
private theorem row1361 : Covered 1361 1362 :=
  one (certified_pair (j:=1361) (d:=51) p29702447 p29702549 (by decide +kernel))
private theorem p29745871 : Nat.Prime 29745871 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (79, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p79 (.cons p163 .nil))))))) (by decide +kernel)
private theorem p46771 : Nat.Prime 46771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p29746357 : Nat.Prime 29746357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (53, 1), (46771, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p46771 .nil)))) (by decide +kernel)
private theorem row1362 : Covered 1362 1363 :=
  one (certified_pair (j:=1362) (d:=243) p29745871 p29746357 (by decide +kernel))
private theorem p33247 : Nat.Prime 33247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p132989 : Nat.Prime 132989 :=
  certified_prime (a:=2) (f:=[(2, 2), (33247, 1)]) (.cons p2 (.cons p33247 .nil)) (by decide +kernel)
private theorem p1063913 : Nat.Prime 1063913 :=
  certified_prime (a:=3) (f:=[(2, 3), (132989, 1)]) (.cons p2 (.cons p132989 .nil)) (by decide +kernel)
private theorem p14894783 : Nat.Prime 14894783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1063913, 1)]) (.cons p2 (.cons p7 (.cons p1063913 .nil))) (by decide +kernel)
private theorem p29789567 : Nat.Prime 29789567 :=
  certified_prime (a:=5) (f:=[(2, 1), (14894783, 1)]) (.cons p2 (.cons p14894783 .nil)) (by decide +kernel)
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p59107 : Nat.Prime 59107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p9851 .nil))) (by decide +kernel)
private theorem p1063927 : Nat.Prime 1063927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (59107, 1)]) (.cons p2 (.cons p3 (.cons p59107 .nil))) (by decide +kernel)
private theorem p29789957 : Nat.Prime 29789957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1063927, 1)]) (.cons p2 (.cons p7 (.cons p1063927 .nil))) (by decide +kernel)
private theorem row1363 : Covered 1363 1364 :=
  one (certified_pair (j:=1363) (d:=195) p29789567 p29789957 (by decide +kernel))
private theorem p29833127 : Nat.Prime 29833127 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (103, 1), (1493, 1)]) (.cons p2 (.cons p97 (.cons p103 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p18787 : Nat.Prime 18787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p29833757 : Nat.Prime 29833757 :=
  certified_prime (a:=2) (f:=[(2, 2), (397, 1), (18787, 1)]) (.cons p2 (.cons p397 (.cons p18787 .nil))) (by decide +kernel)
private theorem row1364 : Covered 1364 1365 :=
  one (certified_pair (j:=1364) (d:=315) p29833127 p29833757 (by decide +kernel))
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p88919 : Nat.Prime 88919 :=
  certified_prime (a:=23) (f:=[(2, 1), (23, 1), (1933, 1)]) (.cons p2 (.cons p23 (.cons p1933 .nil))) (by decide +kernel)
private theorem p177839 : Nat.Prime 177839 :=
  certified_prime (a:=7) (f:=[(2, 1), (88919, 1)]) (.cons p2 (.cons p88919 .nil)) (by decide +kernel)
private theorem p355679 : Nat.Prime 355679 :=
  certified_prime (a:=7) (f:=[(2, 1), (177839, 1)]) (.cons p2 (.cons p177839 .nil)) (by decide +kernel)
private theorem p29877037 : Nat.Prime 29877037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (355679, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p355679 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p995909 : Nat.Prime 995909 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (811, 1)]) (.cons p2 (.cons p307 (.cons p811 .nil))) (by decide +kernel)
private theorem p29877271 : Nat.Prime 29877271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (995909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p995909 .nil)))) (by decide +kernel)
private theorem row1365 : Covered 1365 1366 :=
  one (certified_pair (j:=1365) (d:=117) p29877037 p29877271 (by decide +kernel))
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p29920823 : Nat.Prime 29920823 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1), (9901, 1)]) (.cons p2 (.cons p1511 (.cons p9901 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p393697 : Nat.Prime 393697 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (1367, 1)]) (.cons p2 (.cons p3 (.cons p1367 .nil))) (by decide +kernel)
private theorem p29920973 : Nat.Prime 29920973 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (393697, 1)]) (.cons p2 (.cons p19 (.cons p393697 .nil))) (by decide +kernel)
private theorem row1366 : Covered 1366 1367 :=
  one (certified_pair (j:=1366) (d:=75) p29920823 p29920973 (by decide +kernel))
private theorem p1498223 : Nat.Prime 1498223 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (41, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p151 .nil)))) (by decide +kernel)
private theorem p29964461 : Nat.Prime 29964461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1498223, 1)]) (.cons p2 (.cons p5 (.cons p1498223 .nil))) (by decide +kernel)
private theorem p76441 : Nat.Prime 76441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p2140349 : Nat.Prime 2140349 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (76441, 1)]) (.cons p2 (.cons p7 (.cons p76441 .nil))) (by decide +kernel)
private theorem p29964887 : Nat.Prime 29964887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2140349, 1)]) (.cons p2 (.cons p7 (.cons p2140349 .nil))) (by decide +kernel)
private theorem row1367 : Covered 1367 1368 :=
  one (certified_pair (j:=1367) (d:=213) p29964461 p29964887 (by decide +kernel))
private theorem p1000273 : Nat.Prime 1000273 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p229 .nil))))) (by decide +kernel)
private theorem p30008191 : Nat.Prime 30008191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1000273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1000273 .nil)))) (by decide +kernel)
private theorem p277859 : Nat.Prime 277859 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (89, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p223 .nil)))) (by decide +kernel)
private theorem p30008773 : Nat.Prime 30008773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (277859, 1)]) (.cons p2 (.cons p3 (.cons p277859 .nil))) (by decide +kernel)
private theorem row1368 : Covered 1368 1369 :=
  one (certified_pair (j:=1368) (d:=291) p30008191 p30008773 (by decide +kernel))
private theorem p341501 : Nat.Prime 341501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (683, 1)]) (.cons p2 (.cons p5 (.cons p683 .nil))) (by decide +kernel)
private theorem p683003 : Nat.Prime 683003 :=
  certified_prime (a:=2) (f:=[(2, 1), (341501, 1)]) (.cons p2 (.cons p341501 .nil)) (by decide +kernel)
private theorem p30052133 : Nat.Prime 30052133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (683003, 1)]) (.cons p2 (.cons p11 (.cons p683003 .nil))) (by decide +kernel)
private theorem p13537 : Nat.Prime 13537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p81223 : Nat.Prime 81223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13537, 1)]) (.cons p2 (.cons p3 (.cons p13537 .nil))) (by decide +kernel)
private theorem p30052511 : Nat.Prime 30052511 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (37, 1), (81223, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p81223 .nil)))) (by decide +kernel)
private theorem row1369 : Covered 1369 1370 :=
  one (certified_pair (j:=1369) (d:=189) p30052133 p30052511 (by decide +kernel))
private theorem p30096191 : Nat.Prime 30096191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (23, 1), (71, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p71 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p30096197 : Nat.Prime 30096197 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (211, 2)]) (.cons p2 (.cons p13 (.cons p211 .nil))) (by decide +kernel)
private theorem row1370 : Covered 1370 1371 :=
  one (certified_pair (j:=1370) (d:=3) p30096191 p30096197 (by decide +kernel))
private theorem p30139957 : Nat.Prime 30139957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (83, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p83 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p31793 : Nat.Prime 31793 :=
  certified_prime (a:=3) (f:=[(2, 4), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p63587 : Nat.Prime 63587 :=
  certified_prime (a:=2) (f:=[(2, 1), (31793, 1)]) (.cons p2 (.cons p31793 .nil)) (by decide +kernel)
private theorem p30140239 : Nat.Prime 30140239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (63587, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p63587 .nil)))) (by decide +kernel)
private theorem row1371 : Covered 1371 1372 :=
  one (certified_pair (j:=1371) (d:=141) p30139957 p30140239 (by decide +kernel))
private theorem p1077977 : Nat.Prime 1077977 :=
  certified_prime (a:=3) (f:=[(2, 3), (127, 1), (1061, 1)]) (.cons p2 (.cons p127 (.cons p1061 .nil))) (by decide +kernel)
private theorem p15091679 : Nat.Prime 15091679 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1077977, 1)]) (.cons p2 (.cons p7 (.cons p1077977 .nil))) (by decide +kernel)
private theorem p30183359 : Nat.Prime 30183359 :=
  certified_prime (a:=13) (f:=[(2, 1), (15091679, 1)]) (.cons p2 (.cons p15091679 .nil)) (by decide +kernel)
private theorem p65053 : Nat.Prime 65053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 .nil)))) (by decide +kernel)
private theorem p260213 : Nat.Prime 260213 :=
  certified_prime (a:=2) (f:=[(2, 2), (65053, 1)]) (.cons p2 (.cons p65053 .nil)) (by decide +kernel)
private theorem p30184709 : Nat.Prime 30184709 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (260213, 1)]) (.cons p2 (.cons p29 (.cons p260213 .nil))) (by decide +kernel)
private theorem row1372 : Covered 1372 1373 :=
  one (certified_pair (j:=1372) (d:=675) p30183359 p30184709 (by decide +kernel))
private theorem p657127 : Nat.Prime 657127 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (43, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p283 .nil)))) (by decide +kernel)
private theorem p30227843 : Nat.Prime 30227843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (657127, 1)]) (.cons p2 (.cons p23 (.cons p657127 .nil))) (by decide +kernel)
private theorem p30228161 : Nat.Prime 30228161 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (94463, 1)]) (.cons p2 (.cons p5 (.cons p94463 .nil))) (by decide +kernel)
private theorem row1373 : Covered 1373 1374 :=
  one (certified_pair (j:=1373) (d:=159) p30227843 p30228161 (by decide +kernel))
private theorem p23687 : Nat.Prime 23687 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (911, 1)]) (.cons p2 (.cons p13 (.cons p911 .nil))) (by decide +kernel)
private theorem p30271987 : Nat.Prime 30271987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (71, 1), (23687, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p23687 .nil)))) (by decide +kernel)
private theorem p30272017 : Nat.Prime 30272017 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 2), (1747, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1747 .nil)))) (by decide +kernel)
private theorem row1374 : Covered 1374 1375 :=
  one (certified_pair (j:=1374) (d:=15) p30271987 p30272017 (by decide +kernel))
private theorem p32251 : Nat.Prime 32251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p30315941 : Nat.Prime 30315941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (32251, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p32251 .nil)))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p25867 : Nat.Prime 25867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p15158063 : Nat.Prime 15158063 :=
  certified_prime (a:=5) (f:=[(2, 1), (293, 1), (25867, 1)]) (.cons p2 (.cons p293 (.cons p25867 .nil))) (by decide +kernel)
private theorem p30316127 : Nat.Prime 30316127 :=
  certified_prime (a:=5) (f:=[(2, 1), (15158063, 1)]) (.cons p2 (.cons p15158063 .nil)) (by decide +kernel)
private theorem row1375 : Covered 1375 1376 :=
  one (certified_pair (j:=1375) (d:=93) p30315941 p30316127 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p27253 : Nat.Prime 27253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p30359843 : Nat.Prime 30359843 :=
  certified_prime (a:=2) (f:=[(2, 1), (557, 1), (27253, 1)]) (.cons p2 (.cons p557 (.cons p27253 .nil))) (by decide +kernel)
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p30360353 : Nat.Prime 30360353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (7841, 1)]) (.cons p2 (.cons p11 (.cons p7841 .nil))) (by decide +kernel)
private theorem row1376 : Covered 1376 1377 :=
  one (certified_pair (j:=1376) (d:=255) p30359843 p30360353 (by decide +kernel))
private theorem p30403621 : Nat.Prime 30403621 :=
  certified_prime (a:=21) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p61 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p361961 : Nat.Prime 361961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (9049, 1)]) (.cons p2 (.cons p5 (.cons p9049 .nil))) (by decide +kernel)
private theorem p723923 : Nat.Prime 723923 :=
  certified_prime (a:=2) (f:=[(2, 1), (361961, 1)]) (.cons p2 (.cons p361961 .nil)) (by decide +kernel)
private theorem p30404767 : Nat.Prime 30404767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (723923, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p723923 .nil)))) (by decide +kernel)
private theorem row1377 : Covered 1377 1378 :=
  one (certified_pair (j:=1377) (d:=573) p30403621 p30404767 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p53231 : Nat.Prime 53231 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (5323, 1)]) (.cons p2 (.cons p5 (.cons p5323 .nil))) (by decide +kernel)
private theorem p30448133 : Nat.Prime 30448133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (53231, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p53231 .nil)))) (by decide +kernel)
private theorem p98221 : Nat.Prime 98221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1637 .nil)))) (by decide +kernel)
private theorem p30448511 : Nat.Prime 30448511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (98221, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p98221 .nil)))) (by decide +kernel)
private theorem row1378 : Covered 1378 1379 :=
  one (certified_pair (j:=1378) (d:=189) p30448133 p30448511 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p15246221 : Nat.Prime 15246221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (37, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p30492443 : Nat.Prime 30492443 :=
  certified_prime (a:=2) (f:=[(2, 1), (15246221, 1)]) (.cons p2 (.cons p15246221 .nil)) (by decide +kernel)
private theorem p18593 : Nat.Prime 18593 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p30492521 : Nat.Prime 30492521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (41, 1), (18593, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p18593 .nil)))) (by decide +kernel)
private theorem row1379 : Covered 1379 1380 :=
  one (certified_pair (j:=1379) (d:=39) p30492443 p30492521 (by decide +kernel))
private theorem p36353 : Nat.Prime 36353 :=
  certified_prime (a:=3) (f:=[(2, 9), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p30536521 : Nat.Prime 30536521 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (36353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p36353 .nil))))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p175499 : Nat.Prime 175499 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1867, 1)]) (.cons p2 (.cons p47 (.cons p1867 .nil))) (by decide +kernel)
private theorem p30536827 : Nat.Prime 30536827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (175499, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p175499 .nil)))) (by decide +kernel)
private theorem row1380 : Covered 1380 1381 :=
  one (certified_pair (j:=1380) (d:=153) p30536521 p30536827 (by decide +kernel))
private theorem p14759 : Nat.Prime 14759 :=
  certified_prime (a:=17) (f:=[(2, 1), (47, 1), (157, 1)]) (.cons p2 (.cons p47 (.cons p157 .nil))) (by decide +kernel)
private theorem p206627 : Nat.Prime 206627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (14759, 1)]) (.cons p2 (.cons p7 (.cons p14759 .nil))) (by decide +kernel)
private theorem p15290399 : Nat.Prime 15290399 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (206627, 1)]) (.cons p2 (.cons p37 (.cons p206627 .nil))) (by decide +kernel)
private theorem p30580799 : Nat.Prime 30580799 :=
  certified_prime (a:=7) (f:=[(2, 1), (15290399, 1)]) (.cons p2 (.cons p15290399 .nil)) (by decide +kernel)
private theorem p30580997 : Nat.Prime 30580997 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (269, 1), (293, 1)]) (.cons p2 (.cons p97 (.cons p269 (.cons p293 .nil)))) (by decide +kernel)
private theorem row1381 : Covered 1381 1382 :=
  one (certified_pair (j:=1381) (d:=99) p30580799 p30580997 (by decide +kernel))
private theorem p30625031 : Nat.Prime 30625031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (43, 1), (67, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p67 (.cons p1063 .nil))))) (by decide +kernel)
private theorem p24001 : Nat.Prime 24001 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p30625277 : Nat.Prime 30625277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (24001, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p24001 .nil)))) (by decide +kernel)
private theorem row1382 : Covered 1382 1383 :=
  one (certified_pair (j:=1382) (d:=123) p30625031 p30625277 (by decide +kernel))
private theorem p111121 : Nat.Prime 111121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p463 .nil)))) (by decide +kernel)
private theorem p5111567 : Nat.Prime 5111567 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (111121, 1)]) (.cons p2 (.cons p23 (.cons p111121 .nil))) (by decide +kernel)
private theorem p30669403 : Nat.Prime 30669403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5111567, 1)]) (.cons p2 (.cons p3 (.cons p5111567 .nil))) (by decide +kernel)
private theorem p85193 : Nat.Prime 85193 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (463, 1)]) (.cons p2 (.cons p23 (.cons p463 .nil))) (by decide +kernel)
private theorem p30669481 : Nat.Prime 30669481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (85193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p85193 .nil)))) (by decide +kernel)
private theorem row1383 : Covered 1383 1384 :=
  one (certified_pair (j:=1383) (d:=39) p30669403 p30669481 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p29531 : Nat.Prime 29531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2953, 1)]) (.cons p2 (.cons p5 (.cons p2953 .nil))) (by decide +kernel)
private theorem p59063 : Nat.Prime 59063 :=
  certified_prime (a:=5) (f:=[(2, 1), (29531, 1)]) (.cons p2 (.cons p29531 .nil)) (by decide +kernel)
private theorem p118127 : Nat.Prime 118127 :=
  certified_prime (a:=5) (f:=[(2, 1), (59063, 1)]) (.cons p2 (.cons p59063 .nil)) (by decide +kernel)
private theorem p30713021 : Nat.Prime 30713021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (118127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p118127 .nil)))) (by decide +kernel)
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p168761 : Nat.Prime 168761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4219, 1)]) (.cons p2 (.cons p5 (.cons p4219 .nil))) (by decide +kernel)
private theorem p30714503 : Nat.Prime 30714503 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (168761, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p168761 .nil)))) (by decide +kernel)
private theorem row1384 : Covered 1384 1385 :=
  one (certified_pair (j:=1384) (d:=741) p30713021 p30714503 (by decide +kernel))
private theorem p30758099 : Nat.Prime 30758099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (761, 1), (2887, 1)]) (.cons p2 (.cons p7 (.cons p761 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p1922383 : Nat.Prime 1922383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p30758129 : Nat.Prime 30758129 :=
  certified_prime (a:=3) (f:=[(2, 4), (1922383, 1)]) (.cons p2 (.cons p1922383 .nil)) (by decide +kernel)
private theorem row1385 : Covered 1385 1386 :=
  one (certified_pair (j:=1385) (d:=15) p30758099 p30758129 (by decide +kernel))
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p30802417 : Nat.Prime 30802417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (8123, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p8123 .nil)))) (by decide +kernel)
private theorem p109229 : Nat.Prime 109229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p83 .nil)))) (by decide +kernel)
private theorem p30802579 : Nat.Prime 30802579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (109229, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p109229 .nil)))) (by decide +kernel)
private theorem row1386 : Covered 1386 1387 :=
  one (certified_pair (j:=1386) (d:=81) p30802417 p30802579 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p1285283 : Nat.Prime 1285283 :=
  certified_prime (a:=2) (f:=[(2, 1), (269, 1), (2389, 1)]) (.cons p2 (.cons p269 (.cons p2389 .nil))) (by decide +kernel)
private theorem p7711699 : Nat.Prime 7711699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1285283, 1)]) (.cons p2 (.cons p3 (.cons p1285283 .nil))) (by decide +kernel)
private theorem p30846797 : Nat.Prime 30846797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7711699, 1)]) (.cons p2 (.cons p7711699 .nil)) (by decide +kernel)
private theorem p30847031 : Nat.Prime 30847031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (107, 1), (127, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p127 (.cons p227 .nil))))) (by decide +kernel)
private theorem row1387 : Covered 1387 1388 :=
  one (certified_pair (j:=1387) (d:=117) p30846797 p30847031 (by decide +kernel))
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p514847 : Nat.Prime 514847 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (1879, 1)]) (.cons p2 (.cons p137 (.cons p1879 .nil))) (by decide +kernel)
private theorem p3089083 : Nat.Prime 3089083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (514847, 1)]) (.cons p2 (.cons p3 (.cons p514847 .nil))) (by decide +kernel)
private theorem p30890831 : Nat.Prime 30890831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3089083, 1)]) (.cons p2 (.cons p5 (.cons p3089083 .nil))) (by decide +kernel)
private theorem p208729 : Nat.Prime 208729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p223 .nil)))) (by decide +kernel)
private theorem p30891893 : Nat.Prime 30891893 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (208729, 1)]) (.cons p2 (.cons p37 (.cons p208729 .nil))) (by decide +kernel)
private theorem row1388 : Covered 1388 1389 :=
  one (certified_pair (j:=1388) (d:=531) p30890831 p30891893 (by decide +kernel))
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p42611 : Nat.Prime 42611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4261, 1)]) (.cons p2 (.cons p5 (.cons p4261 .nil))) (by decide +kernel)
private theorem p30935587 : Nat.Prime 30935587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (42611, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p42611 .nil)))) (by decide +kernel)
private theorem p30936097 : Nat.Prime 30936097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (163, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p659 .nil)))) (by decide +kernel)
private theorem row1389 : Covered 1389 1390 :=
  one (certified_pair (j:=1389) (d:=255) p30935587 p30936097 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p23831 : Nat.Prime 23831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p2383 .nil))) (by decide +kernel)
private theorem p619607 : Nat.Prime 619607 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23831, 1)]) (.cons p2 (.cons p13 (.cons p23831 .nil))) (by decide +kernel)
private theorem p30980351 : Nat.Prime 30980351 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 2), (619607, 1)]) (.cons p2 (.cons p5 (.cons p619607 .nil))) (by decide +kernel)
private theorem p30980357 : Nat.Prime 30980357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 4), (23, 2)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem row1390 : Covered 1390 1391 :=
  one (certified_pair (j:=1390) (d:=3) p30980351 p30980357 (by decide +kernel))
private theorem p22129 : Nat.Prime 22129 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p31024859 : Nat.Prime 31024859 :=
  certified_prime (a:=2) (f:=[(2, 1), (701, 1), (22129, 1)]) (.cons p2 (.cons p701 (.cons p22129 .nil))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p31024937 : Nat.Prime 31024937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1889, 1), (2053, 1)]) (.cons p2 (.cons p1889 (.cons p2053 .nil))) (by decide +kernel)
private theorem row1391 : Covered 1391 1392 :=
  one (certified_pair (j:=1391) (d:=39) p31024859 p31024937 (by decide +kernel))
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p23117 : Nat.Prime 23117 :=
  certified_prime (a:=2) (f:=[(2, 2), (5779, 1)]) (.cons p2 (.cons p5779 .nil)) (by decide +kernel)
private theorem p31069249 : Nat.Prime 31069249 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (23117, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23117 .nil)))) (by decide +kernel)
private theorem p31069699 : Nat.Prime 31069699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (223, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p223 (.cons p2111 .nil))))) (by decide +kernel)
private theorem row1392 : Covered 1392 1393 :=
  one (certified_pair (j:=1392) (d:=225) p31069249 p31069699 (by decide +kernel))
private theorem p31114007 : Nat.Prime 31114007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (281, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p281 (.cons p719 .nil))))) (by decide +kernel)
private theorem p7778539 : Nat.Prime 7778539 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (283, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p509 .nil)))) (by decide +kernel)
private theorem p31114157 : Nat.Prime 31114157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7778539, 1)]) (.cons p2 (.cons p7778539 .nil)) (by decide +kernel)
private theorem row1393 : Covered 1393 1394 :=
  one (certified_pair (j:=1393) (d:=75) p31114007 p31114157 (by decide +kernel))
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p31158623 : Nat.Prime 31158623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (277, 1), (5113, 1)]) (.cons p2 (.cons p11 (.cons p277 (.cons p5113 .nil)))) (by decide +kernel)
private theorem p20233 : Nat.Prime 20233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p31158821 : Nat.Prime 31158821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (20233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p20233 .nil))))) (by decide +kernel)
private theorem row1394 : Covered 1394 1395 :=
  one (certified_pair (j:=1394) (d:=99) p31158623 p31158821 (by decide +kernel))
private theorem p346699 : Nat.Prime 346699 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p103 .nil))))) (by decide +kernel)
private theorem p31202911 : Nat.Prime 31202911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (346699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p346699 .nil)))) (by decide +kernel)
private theorem p31203877 : Nat.Prime 31203877 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (11, 1), (37, 1), (6389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p6389 .nil))))) (by decide +kernel)
private theorem row1395 : Covered 1395 1396 :=
  one (certified_pair (j:=1395) (d:=483) p31202911 p31203877 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p822317 : Nat.Prime 822317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (1699, 1)]) (.cons p2 (.cons p11 (.cons p1699 .nil))) (by decide +kernel)
private theorem p31248047 : Nat.Prime 31248047 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (822317, 1)]) (.cons p2 (.cons p19 (.cons p822317 .nil))) (by decide +kernel)
private theorem p217001 : Nat.Prime 217001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7812037 : Nat.Prime 7812037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (217001, 1)]) (.cons p2 (.cons p3 (.cons p217001 .nil))) (by decide +kernel)
private theorem p31248149 : Nat.Prime 31248149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7812037, 1)]) (.cons p2 (.cons p7812037 .nil)) (by decide +kernel)
private theorem row1396 : Covered 1396 1397 :=
  one (certified_pair (j:=1396) (d:=51) p31248047 p31248149 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p11633 : Nat.Prime 11633 :=
  certified_prime (a:=3) (f:=[(2, 4), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p31292771 : Nat.Prime 31292771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (269, 1), (11633, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p11633 .nil)))) (by decide +kernel)
private theorem p18451 : Nat.Prime 18451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p31292897 : Nat.Prime 31292897 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1), (18451, 1)]) (.cons p2 (.cons p53 (.cons p18451 .nil))) (by decide +kernel)
private theorem row1397 : Covered 1397 1398 :=
  one (certified_pair (j:=1397) (d:=63) p31292771 p31292897 (by decide +kernel))
private theorem p31337461 : Nat.Prime 31337461 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (5, 1), (7, 2), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p19 .nil))))))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p141161 : Nat.Prime 141161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3529, 1)]) (.cons p2 (.cons p5 (.cons p3529 .nil))) (by decide +kernel)
private theorem p31337743 : Nat.Prime 31337743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (141161, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p141161 .nil)))) (by decide +kernel)
private theorem row1398 : Covered 1398 1399 :=
  one (certified_pair (j:=1398) (d:=141) p31337461 p31337743 (by decide +kernel))
private theorem p10531 : Nat.Prime 10531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p31382381 : Nat.Prime 31382381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (10531, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p10531 .nil)))) (by decide +kernel)
private theorem p1569121 : Nat.Prime 1569121 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p467 .nil))))) (by decide +kernel)
private theorem p15691211 : Nat.Prime 15691211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1569121, 1)]) (.cons p2 (.cons p5 (.cons p1569121 .nil))) (by decide +kernel)
private theorem p31382423 : Nat.Prime 31382423 :=
  certified_prime (a:=5) (f:=[(2, 1), (15691211, 1)]) (.cons p2 (.cons p15691211 .nil)) (by decide +kernel)
private theorem row1399 : Covered 1399 1400 :=
  one (certified_pair (j:=1399) (d:=21) p31382381 p31382423 (by decide +kernel))
private theorem p20407 : Nat.Prime 20407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 .nil)))) (by decide +kernel)
private theorem p31426781 : Nat.Prime 31426781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (20407, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p20407 .nil))))) (by decide +kernel)
private theorem p119953 : Nat.Prime 119953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p31427687 : Nat.Prime 31427687 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1), (119953, 1)]) (.cons p2 (.cons p131 (.cons p119953 .nil))) (by decide +kernel)
private theorem row1400 : Covered 1400 1401 :=
  one (certified_pair (j:=1400) (d:=453) p31426781 p31427687 (by decide +kernel))
private theorem p31472053 : Nat.Prime 31472053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (73, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 (.cons p971 .nil))))) (by decide +kernel)
private theorem p31472143 : Nat.Prime 31472143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (53, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p53 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row1401 : Covered 1401 1402 :=
  one (certified_pair (j:=1401) (d:=45) p31472053 p31472143 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p31516781 : Nat.Prime 31516781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (389, 1), (4051, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p4051 .nil)))) (by decide +kernel)
private theorem p2251229 : Nat.Prime 2251229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p31517207 : Nat.Prime 31517207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2251229, 1)]) (.cons p2 (.cons p7 (.cons p2251229 .nil))) (by decide +kernel)
private theorem row1402 : Covered 1402 1403 :=
  one (certified_pair (j:=1402) (d:=213) p31516781 p31517207 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p450883 : Nat.Prime 450883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p677 .nil)))) (by decide +kernel)
private theorem p31561811 : Nat.Prime 31561811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (450883, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p450883 .nil)))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1972627 : Nat.Prime 1972627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p2017 .nil)))) (by decide +kernel)
private theorem p31562033 : Nat.Prime 31562033 :=
  certified_prime (a:=3) (f:=[(2, 4), (1972627, 1)]) (.cons p2 (.cons p1972627 .nil)) (by decide +kernel)
private theorem row1403 : Covered 1403 1404 :=
  one (certified_pair (j:=1403) (d:=111) p31561811 p31562033 (by decide +kernel))
private theorem p31606537 : Nat.Prime 31606537 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (59, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p59 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p83617 : Nat.Prime 83617 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p31607227 : Nat.Prime 31607227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (83617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83617 .nil)))) (by decide +kernel)
private theorem row1404 : Covered 1404 1405 :=
  one (certified_pair (j:=1404) (d:=345) p31606537 p31607227 (by decide +kernel))
private theorem p31651817 : Nat.Prime 31651817 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (317, 1), (1783, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p102103 : Nat.Prime 102103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p31651931 : Nat.Prime 31651931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (102103, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p102103 .nil)))) (by decide +kernel)
private theorem row1405 : Covered 1405 1406 :=
  one (certified_pair (j:=1405) (d:=57) p31651817 p31651931 (by decide +kernel))
private theorem p102911 : Nat.Prime 102911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p251 .nil)))) (by decide +kernel)
private theorem p31696589 : Nat.Prime 31696589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (102911, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p102911 .nil)))) (by decide +kernel)
private theorem p834137 : Nat.Prime 834137 :=
  certified_prime (a:=3) (f:=[(2, 3), (127, 1), (821, 1)]) (.cons p2 (.cons p127 (.cons p821 .nil))) (by decide +kernel)
private theorem p31697207 : Nat.Prime 31697207 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (834137, 1)]) (.cons p2 (.cons p19 (.cons p834137 .nil))) (by decide +kernel)
private theorem row1406 : Covered 1406 1407 :=
  one (certified_pair (j:=1406) (d:=309) p31696589 p31697207 (by decide +kernel))
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p99817 : Nat.Prime 99817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p4159 .nil))) (by decide +kernel)
private theorem p31741807 : Nat.Prime 31741807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (99817, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p99817 .nil)))) (by decide +kernel)
private theorem p31742101 : Nat.Prime 31742101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (13, 1), (2713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2713 .nil))))) (by decide +kernel)
private theorem row1407 : Covered 1407 1408 :=
  one (certified_pair (j:=1407) (d:=147) p31741807 p31742101 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p49667 : Nat.Prime 49667 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1307, 1)]) (.cons p2 (.cons p19 (.cons p1307 .nil))) (by decide +kernel)
private theorem p397337 : Nat.Prime 397337 :=
  certified_prime (a:=3) (f:=[(2, 3), (49667, 1)]) (.cons p2 (.cons p49667 .nil)) (by decide +kernel)
private theorem p31786961 : Nat.Prime 31786961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (397337, 1)]) (.cons p2 (.cons p5 (.cons p397337 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p15893561 : Nat.Prime 15893561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (5443, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p5443 .nil)))) (by decide +kernel)
private theorem p31787123 : Nat.Prime 31787123 :=
  certified_prime (a:=2) (f:=[(2, 1), (15893561, 1)]) (.cons p2 (.cons p15893561 .nil)) (by decide +kernel)
private theorem row1408 : Covered 1408 1409 :=
  one (certified_pair (j:=1408) (d:=81) p31786961 p31787123 (by decide +kernel))
private theorem p31832063 : Nat.Prime 31832063 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (149, 1), (2887, 1)]) (.cons p2 (.cons p37 (.cons p149 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p20147 : Nat.Prime 20147 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (1439, 1)]) (.cons p2 (.cons p7 (.cons p1439 .nil))) (by decide +kernel)
private theorem p31832261 : Nat.Prime 31832261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (20147, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p20147 .nil)))) (by decide +kernel)
private theorem row1409 : Covered 1409 1410 :=
  one (certified_pair (j:=1409) (d:=99) p31832063 p31832261 (by decide +kernel))
private theorem p166027 : Nat.Prime 166027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p67 .nil))))) (by decide +kernel)
private theorem p664109 : Nat.Prime 664109 :=
  certified_prime (a:=2) (f:=[(2, 2), (166027, 1)]) (.cons p2 (.cons p166027 .nil)) (by decide +kernel)
private theorem p1328219 : Nat.Prime 1328219 :=
  certified_prime (a:=2) (f:=[(2, 1), (664109, 1)]) (.cons p2 (.cons p664109 .nil)) (by decide +kernel)
private theorem p31877257 : Nat.Prime 31877257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1328219, 1)]) (.cons p2 (.cons p3 (.cons p1328219 .nil))) (by decide +kernel)
private theorem p50599 : Nat.Prime 50599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p31877371 : Nat.Prime 31877371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (50599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p50599 .nil))))) (by decide +kernel)
private theorem row1410 : Covered 1410 1411 :=
  one (certified_pair (j:=1410) (d:=57) p31877257 p31877371 (by decide +kernel))
private theorem p14251 : Nat.Prime 14251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3990281 : Nat.Prime 3990281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (14251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14251 .nil)))) (by decide +kernel)
private theorem p31922249 : Nat.Prime 31922249 :=
  certified_prime (a:=3) (f:=[(2, 3), (3990281, 1)]) (.cons p2 (.cons p3990281 .nil)) (by decide +kernel)
private theorem p31922747 : Nat.Prime 31922747 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (421, 1), (1223, 1)]) (.cons p2 (.cons p31 (.cons p421 (.cons p1223 .nil)))) (by decide +kernel)
private theorem row1411 : Covered 1411 1412 :=
  one (certified_pair (j:=1411) (d:=249) p31922249 p31922747 (by decide +kernel))
private theorem p61007 : Nat.Prime 61007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p59 .nil)))) (by decide +kernel)
private theorem p31967669 : Nat.Prime 31967669 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (61007, 1)]) (.cons p2 (.cons p131 (.cons p61007 .nil))) (by decide +kernel)
private theorem p31967759 : Nat.Prime 31967759 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (199, 1), (2591, 1)]) (.cons p2 (.cons p31 (.cons p199 (.cons p2591 .nil)))) (by decide +kernel)
private theorem row1412 : Covered 1412 1413 :=
  one (certified_pair (j:=1412) (d:=45) p31967669 p31967759 (by decide +kernel))
private theorem p152441 : Nat.Prime 152441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p103 .nil)))) (by decide +kernel)
private theorem p32012611 : Nat.Prime 32012611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (152441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p152441 .nil))))) (by decide +kernel)
private theorem p32013313 : Nat.Prime 32013313 :=
  certified_prime (a:=7) (f:=[(2, 10), (3, 1), (17, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p613 .nil)))) (by decide +kernel)
private theorem row1413 : Covered 1413 1414 :=
  one (certified_pair (j:=1413) (d:=351) p32012611 p32013313 (by decide +kernel))
private theorem p24967 : Nat.Prime 24967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p149803 : Nat.Prime 149803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (24967, 1)]) (.cons p2 (.cons p3 (.cons p24967 .nil))) (by decide +kernel)
private theorem p32057843 : Nat.Prime 32057843 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (149803, 1)]) (.cons p2 (.cons p107 (.cons p149803 .nil))) (by decide +kernel)
private theorem p32058641 : Nat.Prime 32058641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1), (7561, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p7561 .nil)))) (by decide +kernel)
private theorem row1414 : Covered 1414 1415 :=
  one (certified_pair (j:=1414) (d:=399) p32057843 p32058641 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p32103389 : Nat.Prime 32103389 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (79, 1), (5347, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p5347 .nil)))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p32103719 : Nat.Prime 32103719 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (139, 1), (6793, 1)]) (.cons p2 (.cons p17 (.cons p139 (.cons p6793 .nil)))) (by decide +kernel)
private theorem row1415 : Covered 1415 1416 :=
  one (certified_pair (j:=1415) (d:=165) p32103389 p32103719 (by decide +kernel))
private theorem p167441 : Nat.Prime 167441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p32148673 : Nat.Prime 32148673 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (167441, 1)]) (.cons p2 (.cons p3 (.cons p167441 .nil))) (by decide +kernel)
private theorem p32149123 : Nat.Prime 32149123 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (353, 2)]) (.cons p2 (.cons p3 (.cons p43 (.cons p353 .nil)))) (by decide +kernel)
private theorem row1416 : Covered 1416 1417 :=
  one (certified_pair (j:=1416) (d:=225) p32148673 p32149123 (by decide +kernel))
private theorem p328511 : Nat.Prime 328511 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p32194079 : Nat.Prime 32194079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (328511, 1)]) (.cons p2 (.cons p7 (.cons p328511 .nil))) (by decide +kernel)
private theorem p32194469 : Nat.Prime 32194469 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1), (11071, 1)]) (.cons p2 (.cons p727 (.cons p11071 .nil))) (by decide +kernel)
private theorem row1417 : Covered 1417 1418 :=
  one (certified_pair (j:=1417) (d:=195) p32194079 p32194469 (by decide +kernel))
private theorem p11597 : Nat.Prime 11597 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p223 .nil))) (by decide +kernel)
private theorem p32239661 : Nat.Prime 32239661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (139, 1), (11597, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p11597 .nil)))) (by decide +kernel)
private theorem p1465441 : Nat.Prime 1465441 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p71 .nil))))) (by decide +kernel)
private theorem p32239703 : Nat.Prime 32239703 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1465441, 1)]) (.cons p2 (.cons p11 (.cons p1465441 .nil))) (by decide +kernel)
private theorem row1418 : Covered 1418 1419 :=
  one (certified_pair (j:=1418) (d:=21) p32239661 p32239703 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p32284327 : Nat.Prime 32284327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (113, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 (.cons p2801 .nil))))) (by decide +kernel)
private theorem p32285917 : Nat.Prime 32285917 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 2), (13, 1), (149, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p149 (.cons p463 .nil))))) (by decide +kernel)
private theorem row1419 : Covered 1419 1420 :=
  one (certified_pair (j:=1419) (d:=795) p32284327 p32285917 (by decide +kernel))
private theorem p32330411 : Nat.Prime 32330411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (43, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p43 (.cons p467 .nil)))))) (by decide +kernel)
private theorem p65183 : Nat.Prime 65183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4041347 : Nat.Prime 4041347 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (65183, 1)]) (.cons p2 (.cons p31 (.cons p65183 .nil))) (by decide +kernel)
private theorem p32330777 : Nat.Prime 32330777 :=
  certified_prime (a:=3) (f:=[(2, 3), (4041347, 1)]) (.cons p2 (.cons p4041347 .nil)) (by decide +kernel)
private theorem row1420 : Covered 1420 1421 :=
  one (certified_pair (j:=1420) (d:=183) p32330411 p32330777 (by decide +kernel))
private theorem p8629 : Nat.Prime 8629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p2312573 : Nat.Prime 2312573 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (8629, 1)]) (.cons p2 (.cons p67 (.cons p8629 .nil))) (by decide +kernel)
private theorem p32376023 : Nat.Prime 32376023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2312573, 1)]) (.cons p2 (.cons p7 (.cons p2312573 .nil))) (by decide +kernel)
private theorem p40879 : Nat.Prime 40879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p8094043 : Nat.Prime 8094043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (40879, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p40879 .nil)))) (by decide +kernel)
private theorem p32376173 : Nat.Prime 32376173 :=
  certified_prime (a:=2) (f:=[(2, 2), (8094043, 1)]) (.cons p2 (.cons p8094043 .nil)) (by decide +kernel)
private theorem row1421 : Covered 1421 1422 :=
  one (certified_pair (j:=1421) (d:=75) p32376023 p32376173 (by decide +kernel))
private theorem p225149 : Nat.Prime 225149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p32421457 : Nat.Prime 32421457 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (225149, 1)]) (.cons p2 (.cons p3 (.cons p225149 .nil))) (by decide +kernel)
private theorem p12143 : Nat.Prime 12143 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (467, 1)]) (.cons p2 (.cons p13 (.cons p467 .nil))) (by decide +kernel)
private theorem p32421811 : Nat.Prime 32421811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (89, 1), (12143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p12143 .nil))))) (by decide +kernel)
private theorem row1422 : Covered 1422 1423 :=
  one (certified_pair (j:=1422) (d:=177) p32421457 p32421811 (by decide +kernel))
private theorem p16233551 : Nat.Prime 16233551 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 2), (149, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p32467103 : Nat.Prime 32467103 :=
  certified_prime (a:=5) (f:=[(2, 1), (16233551, 1)]) (.cons p2 (.cons p16233551 .nil)) (by decide +kernel)
private theorem p324673 : Nat.Prime 324673 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 .nil)))) (by decide +kernel)
private theorem p32467301 : Nat.Prime 32467301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (324673, 1)]) (.cons p2 (.cons p5 (.cons p324673 .nil))) (by decide +kernel)
private theorem row1423 : Covered 1423 1424 :=
  one (certified_pair (j:=1423) (d:=99) p32467103 p32467301 (by decide +kernel))
private theorem p32512763 : Nat.Prime 32512763 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (127, 1), (6737, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p6737 .nil)))) (by decide +kernel)
private theorem p32512841 : Nat.Prime 32512841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (137, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p137 (.cons p349 .nil))))) (by decide +kernel)
private theorem row1424 : Covered 1424 1425 :=
  one (certified_pair (j:=1424) (d:=39) p32512763 p32512841 (by decide +kernel))
private theorem p25357 : Nat.Prime 25357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p2113 .nil))) (by decide +kernel)
private theorem p32558389 : Nat.Prime 32558389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (107, 1), (25357, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p25357 .nil)))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p32558479 : Nat.Prime 32558479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (131, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p131 (.cons p1801 .nil))))) (by decide +kernel)
private theorem row1425 : Covered 1425 1426 :=
  one (certified_pair (j:=1425) (d:=45) p32558389 p32558479 (by decide +kernel))
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p8150929 : Nat.Prime 8150929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (47, 1), (3613, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p3613 .nil)))) (by decide +kernel)
private theorem p32603717 : Nat.Prime 32603717 :=
  certified_prime (a:=2) (f:=[(2, 2), (8150929, 1)]) (.cons p2 (.cons p8150929 .nil)) (by decide +kernel)
private theorem p32604479 : Nat.Prime 32604479 :=
  certified_prime (a:=13) (f:=[(2, 1), (23, 1), (67, 1), (71, 1), (149, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p71 (.cons p149 .nil))))) (by decide +kernel)
private theorem row1426 : Covered 1426 1427 :=
  one (certified_pair (j:=1426) (d:=381) p32603717 p32604479 (by decide +kernel))
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p16324793 : Nat.Prime 16324793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (3947, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p3947 .nil)))) (by decide +kernel)
private theorem p32649587 : Nat.Prime 32649587 :=
  certified_prime (a:=2) (f:=[(2, 1), (16324793, 1)]) (.cons p2 (.cons p16324793 .nil)) (by decide +kernel)
private theorem p32650001 : Nat.Prime 32650001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 5), (653, 1)]) (.cons p2 (.cons p5 (.cons p653 .nil))) (by decide +kernel)
private theorem row1427 : Covered 1427 1428 :=
  one (certified_pair (j:=1427) (d:=207) p32649587 p32650001 (by decide +kernel))
private theorem p20641 : Nat.Prime 20641 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p247693 : Nat.Prime 247693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (20641, 1)]) (.cons p2 (.cons p3 (.cons p20641 .nil))) (by decide +kernel)
private theorem p32695477 : Nat.Prime 32695477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (247693, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p247693 .nil)))) (by decide +kernel)
private theorem p32695567 : Nat.Prime 32695567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (353, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p353 (.cons p359 .nil))))) (by decide +kernel)
private theorem row1428 : Covered 1428 1429 :=
  one (certified_pair (j:=1428) (d:=45) p32695477 p32695567 (by decide +kernel))
private theorem p86161 : Nat.Prime 86161 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 .nil)))) (by decide +kernel)
private theorem p16370591 : Nat.Prime 16370591 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (86161, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p86161 .nil)))) (by decide +kernel)
private theorem p32741183 : Nat.Prime 32741183 :=
  certified_prime (a:=5) (f:=[(2, 1), (16370591, 1)]) (.cons p2 (.cons p16370591 .nil)) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p32741381 : Nat.Prime 32741381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (97, 1), (2411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p2411 .nil))))) (by decide +kernel)
private theorem row1429 : Covered 1429 1430 :=
  one (certified_pair (j:=1429) (d:=99) p32741183 p32741381 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p3278701 : Nat.Prime 3278701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (3643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3643 .nil)))) (by decide +kernel)
private theorem p32787011 : Nat.Prime 32787011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3278701, 1)]) (.cons p2 (.cons p5 (.cons p3278701 .nil))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p32787137 : Nat.Prime 32787137 :=
  certified_prime (a:=3) (f:=[(2, 6), (467, 1), (1097, 1)]) (.cons p2 (.cons p467 (.cons p1097 .nil))) (by decide +kernel)
private theorem row1430 : Covered 1430 1431 :=
  one (certified_pair (j:=1430) (d:=63) p32787011 p32787137 (by decide +kernel))
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p124367 : Nat.Prime 124367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (5653, 1)]) (.cons p2 (.cons p11 (.cons p5653 .nil))) (by decide +kernel)
private theorem p32832889 : Nat.Prime 32832889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (124367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p124367 .nil)))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p176521 : Nat.Prime 176521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p32832907 : Nat.Prime 32832907 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (31, 1), (176521, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p176521 .nil)))) (by decide +kernel)
private theorem row1431 : Covered 1431 1432 :=
  one (certified_pair (j:=1431) (d:=9) p32832889 p32832907 (by decide +kernel))
private theorem p32878229 : Nat.Prime 32878229 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (31, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p41 (.cons p223 .nil))))) (by decide +kernel)
private theorem p7459 : Nat.Prime 7459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p8219819 : Nat.Prime 8219819 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (7459, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p7459 .nil)))) (by decide +kernel)
private theorem p16439639 : Nat.Prime 16439639 :=
  certified_prime (a:=13) (f:=[(2, 1), (8219819, 1)]) (.cons p2 (.cons p8219819 .nil)) (by decide +kernel)
private theorem p32879279 : Nat.Prime 32879279 :=
  certified_prime (a:=11) (f:=[(2, 1), (16439639, 1)]) (.cons p2 (.cons p16439639 .nil)) (by decide +kernel)
private theorem row1432 : Covered 1432 1433 :=
  one (certified_pair (j:=1432) (d:=525) p32878229 p32879279 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p32924543 : Nat.Prime 32924543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (107, 1), (709, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p107 (.cons p709 .nil))))) (by decide +kernel)
private theorem p1646237 : Nat.Prime 1646237 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (21661, 1)]) (.cons p2 (.cons p19 (.cons p21661 .nil))) (by decide +kernel)
private theorem p32924741 : Nat.Prime 32924741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1646237, 1)]) (.cons p2 (.cons p5 (.cons p1646237 .nil))) (by decide +kernel)
private theorem row1433 : Covered 1433 1434 :=
  one (certified_pair (j:=1433) (d:=99) p32924543 p32924741 (by decide +kernel))
private theorem p11593 : Nat.Prime 11593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p32970493 : Nat.Prime 32970493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (79, 1), (11593, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p11593 .nil)))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p32970631 : Nat.Prime 32970631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p2039 .nil)))))) (by decide +kernel)
private theorem row1434 : Covered 1434 1435 :=
  one (certified_pair (j:=1434) (d:=69) p32970493 p32970631 (by decide +kernel))
private theorem p41687 : Nat.Prime 41687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1097, 1)]) (.cons p2 (.cons p19 (.cons p1097 .nil))) (by decide +kernel)
private theorem p250123 : Nat.Prime 250123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41687, 1)]) (.cons p2 (.cons p3 (.cons p41687 .nil))) (by decide +kernel)
private theorem p1500739 : Nat.Prime 1500739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (250123, 1)]) (.cons p2 (.cons p3 (.cons p250123 .nil))) (by decide +kernel)
private theorem p33016259 : Nat.Prime 33016259 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1500739, 1)]) (.cons p2 (.cons p11 (.cons p1500739 .nil))) (by decide +kernel)
private theorem p515887 : Nat.Prime 515887 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p173 .nil))))) (by decide +kernel)
private theorem p33016769 : Nat.Prime 33016769 :=
  certified_prime (a:=3) (f:=[(2, 6), (515887, 1)]) (.cons p2 (.cons p515887 .nil)) (by decide +kernel)
private theorem row1435 : Covered 1435 1436 :=
  one (certified_pair (j:=1435) (d:=255) p33016259 p33016769 (by decide +kernel))
private theorem p258299 : Nat.Prime 258299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (71, 1), (107, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p107 .nil)))) (by decide +kernel)
private theorem p33062273 : Nat.Prime 33062273 :=
  certified_prime (a:=3) (f:=[(2, 7), (258299, 1)]) (.cons p2 (.cons p258299 .nil)) (by decide +kernel)
private theorem p33062723 : Nat.Prime 33062723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (73, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p73 (.cons p173 .nil)))))) (by decide +kernel)
private theorem row1436 : Covered 1436 1437 :=
  one (certified_pair (j:=1436) (d:=225) p33062273 p33062723 (by decide +kernel))
private theorem p30319 : Nat.Prime 30319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p163 .nil)))) (by decide +kernel)
private theorem p33108349 : Nat.Prime 33108349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (30319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p30319 .nil))))) (by decide +kernel)
private theorem p33108679 : Nat.Prime 33108679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (131, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p131 (.cons p739 .nil))))) (by decide +kernel)
private theorem row1437 : Covered 1437 1438 :=
  one (certified_pair (j:=1437) (d:=165) p33108349 p33108679 (by decide +kernel))
private theorem p33154367 : Nat.Prime 33154367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (127, 1), (643, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p127 (.cons p643 .nil))))) (by decide +kernel)
private theorem p172681 : Nat.Prime 172681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p8288689 : Nat.Prime 8288689 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (172681, 1)]) (.cons p2 (.cons p3 (.cons p172681 .nil))) (by decide +kernel)
private theorem p33154757 : Nat.Prime 33154757 :=
  certified_prime (a:=2) (f:=[(2, 2), (8288689, 1)]) (.cons p2 (.cons p8288689 .nil)) (by decide +kernel)
private theorem row1438 : Covered 1438 1439 :=
  one (certified_pair (j:=1438) (d:=195) p33154367 p33154757 (by decide +kernel))
private theorem p33200483 : Nat.Prime 33200483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (991, 1), (2393, 1)]) (.cons p2 (.cons p7 (.cons p991 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p33200801 : Nat.Prime 33200801 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (47, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p883 .nil)))) (by decide +kernel)
private theorem row1439 : Covered 1439 1440 :=
  one (certified_pair (j:=1439) (d:=159) p33200483 p33200801 (by decide +kernel))
private theorem p33246289 : Nat.Prime 33246289 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 5), (17, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p503 .nil)))) (by decide +kernel)
private theorem p104551 : Nat.Prime 104551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p33247219 : Nat.Prime 33247219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (104551, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p104551 .nil)))) (by decide +kernel)
private theorem row1440 : Covered 1440 1441 :=
  one (certified_pair (j:=1440) (d:=465) p33246289 p33247219 (by decide +kernel))
private theorem p33292577 : Nat.Prime 33292577 :=
  certified_prime (a:=3) (f:=[(2, 5), (719, 1), (1447, 1)]) (.cons p2 (.cons p719 (.cons p1447 .nil))) (by decide +kernel)
private theorem p82003 : Nat.Prime 82003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p173 .nil)))) (by decide +kernel)
private theorem p33293219 : Nat.Prime 33293219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (82003, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p82003 .nil)))) (by decide +kernel)
private theorem row1441 : Covered 1441 1442 :=
  one (certified_pair (j:=1441) (d:=321) p33292577 p33293219 (by decide +kernel))
private theorem p12329 : Nat.Prime 12329 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p24659 : Nat.Prime 24659 :=
  certified_prime (a:=2) (f:=[(2, 1), (12329, 1)]) (.cons p2 (.cons p12329 .nil)) (by decide +kernel)
private theorem p33338969 : Nat.Prime 33338969 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (24659, 1)]) (.cons p2 (.cons p13 (.cons p24659 .nil))) (by decide +kernel)
private theorem p6829 : Nat.Prime 6829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p33339179 : Nat.Prime 33339179 :=
  certified_prime (a:=2) (f:=[(2, 1), (2441, 1), (6829, 1)]) (.cons p2 (.cons p2441 (.cons p6829 .nil))) (by decide +kernel)
private theorem row1442 : Covered 1442 1443 :=
  one (certified_pair (j:=1442) (d:=105) p33338969 p33339179 (by decide +kernel))
private theorem p7283 : Nat.Prime 7283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p331 .nil))) (by decide +kernel)
private theorem p33385273 : Nat.Prime 33385273 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (191, 1), (7283, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p7283 .nil)))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p33385291 : Nat.Prime 33385291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (179, 1), (6217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p6217 .nil))))) (by decide +kernel)
private theorem row1443 : Covered 1443 1444 :=
  one (certified_pair (j:=1443) (d:=9) p33385273 p33385291 (by decide +kernel))
private theorem p66863 : Nat.Prime 66863 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (331, 1)]) (.cons p2 (.cons p101 (.cons p331 .nil))) (by decide +kernel)
private theorem p33431501 : Nat.Prime 33431501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (66863, 1)]) (.cons p2 (.cons p5 (.cons p66863 .nil))) (by decide +kernel)
private theorem p1671577 : Nat.Prime 1671577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p241 .nil)))) (by decide +kernel)
private theorem p16715771 : Nat.Prime 16715771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1671577, 1)]) (.cons p2 (.cons p5 (.cons p1671577 .nil))) (by decide +kernel)
private theorem p33431543 : Nat.Prime 33431543 :=
  certified_prime (a:=5) (f:=[(2, 1), (16715771, 1)]) (.cons p2 (.cons p16715771 .nil)) (by decide +kernel)
private theorem row1444 : Covered 1444 1445 :=
  one (certified_pair (j:=1444) (d:=21) p33431501 p33431543 (by decide +kernel))
private theorem p33477659 : Nat.Prime 33477659 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (29, 1), (1787, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p29 (.cons p1787 .nil))))) (by decide +kernel)
private theorem p33477929 : Nat.Prime 33477929 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (557, 1), (683, 1)]) (.cons p2 (.cons p11 (.cons p557 (.cons p683 .nil)))) (by decide +kernel)
private theorem row1445 : Covered 1445 1446 :=
  one (certified_pair (j:=1445) (d:=135) p33477659 p33477929 (by decide +kernel))
private theorem p107449 : Nat.Prime 107449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p33524089 : Nat.Prime 33524089 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (13, 1), (107449, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107449 .nil)))) (by decide +kernel)
private theorem p33524107 : Nat.Prime 33524107 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (149, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p149 (.cons p487 .nil)))))) (by decide +kernel)
private theorem row1446 : Covered 1446 1447 :=
  one (certified_pair (j:=1446) (d:=9) p33524089 p33524107 (by decide +kernel))
private theorem p699383 : Nat.Prime 699383 :=
  certified_prime (a:=5) (f:=[(2, 1), (241, 1), (1451, 1)]) (.cons p2 (.cons p241 (.cons p1451 .nil))) (by decide +kernel)
private theorem p8392597 : Nat.Prime 8392597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (699383, 1)]) (.cons p2 (.cons p3 (.cons p699383 .nil))) (by decide +kernel)
private theorem p33570389 : Nat.Prime 33570389 :=
  certified_prime (a:=2) (f:=[(2, 2), (8392597, 1)]) (.cons p2 (.cons p8392597 .nil)) (by decide +kernel)
private theorem p42929 : Nat.Prime 42929 :=
  certified_prime (a:=3) (f:=[(2, 4), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p33570479 : Nat.Prime 33570479 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (23, 1), (42929, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p42929 .nil)))) (by decide +kernel)
private theorem row1447 : Covered 1447 1448 :=
  one (certified_pair (j:=1447) (d:=45) p33570389 p33570479 (by decide +kernel))
private theorem p32077 : Nat.Prime 32077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p33616697 : Nat.Prime 33616697 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (32077, 1)]) (.cons p2 (.cons p131 (.cons p32077 .nil))) (by decide +kernel)
private theorem p4202113 : Nat.Prime 4202113 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (31, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p353 .nil)))) (by decide +kernel)
private theorem p16808453 : Nat.Prime 16808453 :=
  certified_prime (a:=2) (f:=[(2, 2), (4202113, 1)]) (.cons p2 (.cons p4202113 .nil)) (by decide +kernel)
private theorem p33616907 : Nat.Prime 33616907 :=
  certified_prime (a:=2) (f:=[(2, 1), (16808453, 1)]) (.cons p2 (.cons p16808453 .nil)) (by decide +kernel)
private theorem row1448 : Covered 1448 1449 :=
  one (certified_pair (j:=1448) (d:=105) p33616697 p33616907 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p33662971 : Nat.Prime 33662971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (37, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p919 .nil)))))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p33663433 : Nat.Prime 33663433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (29, 1), (4397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p4397 .nil))))) (by decide +kernel)
private theorem row1449 : Covered 1449 1450 :=
  one (certified_pair (j:=1449) (d:=231) p33662971 p33663433 (by decide +kernel))
private theorem p141637 : Nat.Prime 141637 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p33709607 : Nat.Prime 33709607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (141637, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p141637 .nil)))) (by decide +kernel)
private theorem p1685483 : Nat.Prime 1685483 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (89, 1), (557, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p557 .nil)))) (by decide +kernel)
private theorem p33709661 : Nat.Prime 33709661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1685483, 1)]) (.cons p2 (.cons p5 (.cons p1685483 .nil))) (by decide +kernel)
private theorem row1450 : Covered 1450 1451 :=
  one (certified_pair (j:=1450) (d:=27) p33709607 p33709661 (by decide +kernel))
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p33755987 : Nat.Prime 33755987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (251, 1), (6113, 1)]) (.cons p2 (.cons p11 (.cons p251 (.cons p6113 .nil)))) (by decide +kernel)
private theorem p31489 : Nat.Prime 31489 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p33756209 : Nat.Prime 33756209 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (31489, 1)]) (.cons p2 (.cons p67 (.cons p31489 .nil))) (by decide +kernel)
private theorem row1451 : Covered 1451 1452 :=
  one (certified_pair (j:=1451) (d:=111) p33755987 p33756209 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p33802591 : Nat.Prime 33802591 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (311, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p3623 .nil))))) (by decide +kernel)
private theorem p33802597 : Nat.Prime 33802597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (17, 2), (19, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem row1452 : Covered 1452 1453 :=
  one (certified_pair (j:=1452) (d:=3) p33802591 p33802597 (by decide +kernel))
private theorem p12211 : Nat.Prime 12211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p219799 : Nat.Prime 219799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (12211, 1)]) (.cons p2 (.cons p3 (.cons p12211 .nil))) (by decide +kernel)
private theorem p33849047 : Nat.Prime 33849047 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (219799, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p219799 .nil)))) (by decide +kernel)
private theorem p33849197 : Nat.Prime 33849197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1657, 1), (5107, 1)]) (.cons p2 (.cons p1657 (.cons p5107 .nil))) (by decide +kernel)
private theorem row1453 : Covered 1453 1454 :=
  one (certified_pair (j:=1453) (d:=75) p33849047 p33849197 (by decide +kernel))
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p33895517 : Nat.Prime 33895517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1193, 1), (7103, 1)]) (.cons p2 (.cons p1193 (.cons p7103 .nil))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p16947923 : Nat.Prime 16947923 :=
  certified_prime (a:=2) (f:=[(2, 1), (2447, 1), (3463, 1)]) (.cons p2 (.cons p2447 (.cons p3463 .nil))) (by decide +kernel)
private theorem p33895847 : Nat.Prime 33895847 :=
  certified_prime (a:=5) (f:=[(2, 1), (16947923, 1)]) (.cons p2 (.cons p16947923 .nil)) (by decide +kernel)
private theorem row1454 : Covered 1454 1455 :=
  one (certified_pair (j:=1454) (d:=165) p33895517 p33895847 (by decide +kernel))
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p33942187 : Nat.Prime 33942187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (83, 1), (7573, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p7573 .nil)))) (by decide +kernel)
private theorem p14887 : Nat.Prime 14887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (827, 1)]) (.cons p2 (.cons p3 (.cons p827 .nil))) (by decide +kernel)
private theorem p33942361 : Nat.Prime 33942361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (14887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p14887 .nil))))) (by decide +kernel)
private theorem row1455 : Covered 1455 1456 :=
  one (certified_pair (j:=1455) (d:=87) p33942187 p33942361 (by decide +kernel))
private theorem p57413 : Nat.Prime 57413 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (463, 1)]) (.cons p2 (.cons p31 (.cons p463 .nil))) (by decide +kernel)
private theorem p114827 : Nat.Prime 114827 :=
  certified_prime (a:=2) (f:=[(2, 1), (57413, 1)]) (.cons p2 (.cons p57413 .nil)) (by decide +kernel)
private theorem p33988793 : Nat.Prime 33988793 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (114827, 1)]) (.cons p2 (.cons p37 (.cons p114827 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p16994501 : Nat.Prime 16994501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (41, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p829 .nil)))) (by decide +kernel)
private theorem p33989003 : Nat.Prime 33989003 :=
  certified_prime (a:=2) (f:=[(2, 1), (16994501, 1)]) (.cons p2 (.cons p16994501 .nil)) (by decide +kernel)
private theorem row1456 : Covered 1456 1457 :=
  one (certified_pair (j:=1456) (d:=105) p33988793 p33989003 (by decide +kernel))
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p3403531 : Nat.Prime 3403531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2909 .nil))))) (by decide +kernel)
private theorem p34035311 : Nat.Prime 34035311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3403531, 1)]) (.cons p2 (.cons p5 (.cons p3403531 .nil))) (by decide +kernel)
private theorem p8508949 : Nat.Prime 8508949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p499 .nil))))) (by decide +kernel)
private theorem p34035797 : Nat.Prime 34035797 :=
  certified_prime (a:=2) (f:=[(2, 2), (8508949, 1)]) (.cons p2 (.cons p8508949 .nil)) (by decide +kernel)
private theorem row1457 : Covered 1457 1458 :=
  one (certified_pair (j:=1457) (d:=243) p34035311 p34035797 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p26921 : Nat.Prime 26921 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p673 .nil))) (by decide +kernel)
private theorem p34081987 : Nat.Prime 34081987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (211, 1), (26921, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p26921 .nil)))) (by decide +kernel)
private theorem p34082497 : Nat.Prime 34082497 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (7, 1), (79, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p107 .nil))))) (by decide +kernel)
private theorem row1458 : Covered 1458 1459 :=
  one (certified_pair (j:=1458) (d:=255) p34081987 p34082497 (by decide +kernel))
private theorem p34128221 : Nat.Prime 34128221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (317, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p317 (.cons p769 .nil))))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p34129703 : Nat.Prime 34129703 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (229, 1), (1733, 1)]) (.cons p2 (.cons p43 (.cons p229 (.cons p1733 .nil)))) (by decide +kernel)
private theorem row1459 : Covered 1459 1460 :=
  one (certified_pair (j:=1459) (d:=741) p34128221 p34129703 (by decide +kernel))
private theorem p42719 : Nat.Prime 42719 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p85439 : Nat.Prime 85439 :=
  certified_prime (a:=7) (f:=[(2, 1), (42719, 1)]) (.cons p2 (.cons p42719 .nil)) (by decide +kernel)
private theorem p1708781 : Nat.Prime 1708781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (85439, 1)]) (.cons p2 (.cons p5 (.cons p85439 .nil))) (by decide +kernel)
private theorem p34175621 : Nat.Prime 34175621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1708781, 1)]) (.cons p2 (.cons p5 (.cons p1708781 .nil))) (by decide +kernel)
private theorem p13267 : Nat.Prime 13267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2441129 : Nat.Prime 2441129 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (13267, 1)]) (.cons p2 (.cons p23 (.cons p13267 .nil))) (by decide +kernel)
private theorem p34175807 : Nat.Prime 34175807 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2441129, 1)]) (.cons p2 (.cons p7 (.cons p2441129 .nil))) (by decide +kernel)
private theorem row1460 : Covered 1460 1461 :=
  one (certified_pair (j:=1460) (d:=93) p34175621 p34175807 (by decide +kernel))
private theorem p712967 : Nat.Prime 712967 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (3461, 1)]) (.cons p2 (.cons p103 (.cons p3461 .nil))) (by decide +kernel)
private theorem p34222417 : Nat.Prime 34222417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (712967, 1)]) (.cons p2 (.cons p3 (.cons p712967 .nil))) (by decide +kernel)
private theorem p34222579 : Nat.Prime 34222579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (541, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p541 (.cons p811 .nil))))) (by decide +kernel)
private theorem row1461 : Covered 1461 1462 :=
  one (certified_pair (j:=1461) (d:=81) p34222417 p34222579 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1)]) (.cons p2 (.cons p5711 .nil)) (by decide +kernel)
private theorem p342691 : Nat.Prime 342691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11423 .nil)))) (by decide +kernel)
private theorem p34269101 : Nat.Prime 34269101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (342691, 1)]) (.cons p2 (.cons p5 (.cons p342691 .nil))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p13397 : Nat.Prime 13397 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p197 .nil))) (by decide +kernel)
private theorem p34269527 : Nat.Prime 34269527 :=
  certified_prime (a:=5) (f:=[(2, 1), (1279, 1), (13397, 1)]) (.cons p2 (.cons p1279 (.cons p13397 .nil))) (by decide +kernel)
private theorem row1462 : Covered 1462 1463 :=
  one (certified_pair (j:=1462) (d:=213) p34269101 p34269527 (by decide +kernel))
private theorem p276739 : Nat.Prime 276739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p599 .nil))))) (by decide +kernel)
private theorem p34315637 : Nat.Prime 34315637 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (276739, 1)]) (.cons p2 (.cons p31 (.cons p276739 .nil))) (by decide +kernel)
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p34316687 : Nat.Prime 34316687 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (37, 1), (15991, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p15991 .nil)))) (by decide +kernel)
private theorem row1463 : Covered 1463 1464 :=
  one (certified_pair (j:=1463) (d:=525) p34315637 p34316687 (by decide +kernel))
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p22027 : Nat.Prime 22027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3671, 1)]) (.cons p2 (.cons p3 (.cons p3671 .nil))) (by decide +kernel)
private theorem p34362121 : Nat.Prime 34362121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (22027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p22027 .nil))))) (by decide +kernel)
private theorem p477277 : Nat.Prime 477277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1283 .nil)))) (by decide +kernel)
private theorem p1909109 : Nat.Prime 1909109 :=
  certified_prime (a:=2) (f:=[(2, 2), (477277, 1)]) (.cons p2 (.cons p477277 .nil)) (by decide +kernel)
private theorem p34363963 : Nat.Prime 34363963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1909109, 1)]) (.cons p2 (.cons p3 (.cons p1909109 .nil))) (by decide +kernel)
private theorem row1464 : Covered 1464 1465 :=
  one (certified_pair (j:=1464) (d:=921) p34362121 p34363963 (by decide +kernel))
private theorem p78203 : Nat.Prime 78203 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (641, 1)]) (.cons p2 (.cons p61 (.cons p641 .nil))) (by decide +kernel)
private theorem p34409321 : Nat.Prime 34409321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (78203, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p78203 .nil)))) (by decide +kernel)
private theorem p43891 : Nat.Prime 43891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p1228949 : Nat.Prime 1228949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43891, 1)]) (.cons p2 (.cons p7 (.cons p43891 .nil))) (by decide +kernel)
private theorem p2457899 : Nat.Prime 2457899 :=
  certified_prime (a:=2) (f:=[(2, 1), (1228949, 1)]) (.cons p2 (.cons p1228949 .nil)) (by decide +kernel)
private theorem p34410587 : Nat.Prime 34410587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2457899, 1)]) (.cons p2 (.cons p7 (.cons p2457899 .nil))) (by decide +kernel)
private theorem row1465 : Covered 1465 1466 :=
  one (certified_pair (j:=1465) (d:=633) p34409321 p34410587 (by decide +kernel))
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p34456883 : Nat.Prime 34456883 :=
  certified_prime (a:=2) (f:=[(2, 1), (1327, 1), (12983, 1)]) (.cons p2 (.cons p1327 (.cons p12983 .nil))) (by decide +kernel)
private theorem p307651 : Nat.Prime 307651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p293 .nil))))) (by decide +kernel)
private theorem p34456913 : Nat.Prime 34456913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (307651, 1)]) (.cons p2 (.cons p7 (.cons p307651 .nil))) (by decide +kernel)
private theorem row1466 : Covered 1466 1467 :=
  one (certified_pair (j:=1466) (d:=15) p34456883 p34456913 (by decide +kernel))
private theorem p34503871 : Nat.Prime 34503871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (71, 1), (97, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p97 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p34503877 : Nat.Prime 34503877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (89, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem row1467 : Covered 1467 1468 :=
  one (certified_pair (j:=1467) (d:=3) p34503871 p34503877 (by decide +kernel))
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p32843 : Nat.Prime 32843 :=
  certified_prime (a:=2) (f:=[(2, 1), (16421, 1)]) (.cons p2 (.cons p16421 .nil)) (by decide +kernel)
private theorem p34550837 : Nat.Prime 34550837 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (32843, 1)]) (.cons p2 (.cons p263 (.cons p32843 .nil))) (by decide +kernel)
private theorem p557273 : Nat.Prime 557273 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (1699, 1)]) (.cons p2 (.cons p41 (.cons p1699 .nil))) (by decide +kernel)
private theorem p34550927 : Nat.Prime 34550927 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (557273, 1)]) (.cons p2 (.cons p31 (.cons p557273 .nil))) (by decide +kernel)
private theorem row1468 : Covered 1468 1469 :=
  one (certified_pair (j:=1468) (d:=45) p34550837 p34550927 (by decide +kernel))
private theorem p266137 : Nat.Prime 266137 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (13, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p853 .nil)))) (by decide +kernel)
private theorem p34597811 : Nat.Prime 34597811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (266137, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p266137 .nil)))) (by decide +kernel)
private theorem p34598033 : Nat.Prime 34598033 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (541, 1), (571, 1)]) (.cons p2 (.cons p7 (.cons p541 (.cons p571 .nil)))) (by decide +kernel)
private theorem row1469 : Covered 1469 1470 :=
  one (certified_pair (j:=1469) (d:=111) p34597811 p34598033 (by decide +kernel))
private theorem p34644721 : Nat.Prime 34644721 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p45827 : Nat.Prime 45827 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2083, 1)]) (.cons p2 (.cons p11 (.cons p2083 .nil))) (by decide +kernel)
private theorem p641579 : Nat.Prime 641579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (45827, 1)]) (.cons p2 (.cons p7 (.cons p45827 .nil))) (by decide +kernel)
private theorem p34645267 : Nat.Prime 34645267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (641579, 1)]) (.cons p2 (.cons p3 (.cons p641579 .nil))) (by decide +kernel)
private theorem row1470 : Covered 1470 1471 :=
  one (certified_pair (j:=1470) (d:=273) p34644721 p34645267 (by decide +kernel))
private theorem p29753 : Nat.Prime 29753 :=
  certified_prime (a:=3) (f:=[(2, 3), (3719, 1)]) (.cons p2 (.cons p3719 .nil)) (by decide +kernel)
private theorem p34691999 : Nat.Prime 34691999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (53, 1), (29753, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p29753 .nil)))) (by decide +kernel)
private theorem p16091 : Nat.Prime 16091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1609, 1)]) (.cons p2 (.cons p5 (.cons p1609 .nil))) (by decide +kernel)
private theorem p34692197 : Nat.Prime 34692197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (16091, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p16091 .nil)))) (by decide +kernel)
private theorem row1471 : Covered 1471 1472 :=
  one (certified_pair (j:=1471) (d:=99) p34691999 p34692197 (by decide +kernel))
private theorem p17369603 : Nat.Prime 17369603 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (257, 1), (719, 1)]) (.cons p2 (.cons p47 (.cons p257 (.cons p719 .nil)))) (by decide +kernel)
private theorem p34739207 : Nat.Prime 34739207 :=
  certified_prime (a:=5) (f:=[(2, 1), (17369603, 1)]) (.cons p2 (.cons p17369603 .nil)) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p1736963 : Nat.Prime 1736963 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (11897, 1)]) (.cons p2 (.cons p73 (.cons p11897 .nil))) (by decide +kernel)
private theorem p34739261 : Nat.Prime 34739261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (1736963, 1)]) (.cons p2 (.cons p5 (.cons p1736963 .nil))) (by decide +kernel)
private theorem row1472 : Covered 1472 1473 :=
  one (certified_pair (j:=1472) (d:=27) p34739207 p34739261 (by decide +kernel))
private theorem p50857 : Nat.Prime 50857 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p305143 : Nat.Prime 305143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (50857, 1)]) (.cons p2 (.cons p3 (.cons p50857 .nil))) (by decide +kernel)
private theorem p34786303 : Nat.Prime 34786303 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (19, 1), (305143, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p305143 .nil)))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p34786501 : Nat.Prime 34786501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (7, 1), (3313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3313 .nil))))) (by decide +kernel)
private theorem row1473 : Covered 1473 1474 :=
  one (certified_pair (j:=1473) (d:=99) p34786303 p34786501 (by decide +kernel))
private theorem p17416643 : Nat.Prime 17416643 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (151, 1), (571, 1)]) (.cons p2 (.cons p101 (.cons p151 (.cons p571 .nil)))) (by decide +kernel)
private theorem p34833287 : Nat.Prime 34833287 :=
  certified_prime (a:=5) (f:=[(2, 1), (17416643, 1)]) (.cons p2 (.cons p17416643 .nil)) (by decide +kernel)
private theorem p35257 : Nat.Prime 35257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p113 .nil)))) (by decide +kernel)
private theorem p34833917 : Nat.Prime 34833917 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (35257, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p35257 .nil)))) (by decide +kernel)
private theorem row1474 : Covered 1474 1475 :=
  one (certified_pair (j:=1474) (d:=315) p34833287 p34833917 (by decide +kernel))
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p34880777 : Nat.Prime 34880777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (61, 1), (10211, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p10211 .nil)))) (by decide +kernel)
private theorem p34880891 : Nat.Prime 34880891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (53, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p53 (.cons p193 .nil)))))) (by decide +kernel)
private theorem row1475 : Covered 1475 1476 :=
  one (certified_pair (j:=1475) (d:=57) p34880777 p34880891 (by decide +kernel))
private theorem p831619 : Nat.Prime 831619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p983 .nil)))) (by decide +kernel)
private theorem p34927999 : Nat.Prime 34927999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (831619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p831619 .nil)))) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p93893 : Nat.Prime 93893 :=
  certified_prime (a:=2) (f:=[(2, 2), (23473, 1)]) (.cons p2 (.cons p23473 .nil)) (by decide +kernel)
private theorem p34928197 : Nat.Prime 34928197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (93893, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p93893 .nil)))) (by decide +kernel)
private theorem row1476 : Covered 1476 1477 :=
  one (certified_pair (j:=1476) (d:=99) p34927999 p34928197 (by decide +kernel))
private theorem p8743837 : Nat.Prime 8743837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (251, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p2903 .nil)))) (by decide +kernel)
private theorem p34975349 : Nat.Prime 34975349 :=
  certified_prime (a:=2) (f:=[(2, 2), (8743837, 1)]) (.cons p2 (.cons p8743837 .nil)) (by decide +kernel)
private theorem p148201 : Nat.Prime 148201 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p17487719 : Nat.Prime 17487719 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (148201, 1)]) (.cons p2 (.cons p59 (.cons p148201 .nil))) (by decide +kernel)
private theorem p34975439 : Nat.Prime 34975439 :=
  certified_prime (a:=7) (f:=[(2, 1), (17487719, 1)]) (.cons p2 (.cons p17487719 .nil)) (by decide +kernel)
private theorem row1477 : Covered 1477 1478 :=
  one (certified_pair (j:=1477) (d:=45) p34975349 p34975439 (by decide +kernel))
private theorem p8563 : Nat.Prime 8563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p1427 .nil))) (by decide +kernel)
private theorem p35022671 : Nat.Prime 35022671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (409, 1), (8563, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p8563 .nil)))) (by decide +kernel)
private theorem p35022773 : Nat.Prime 35022773 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (277, 1), (433, 1)]) (.cons p2 (.cons p73 (.cons p277 (.cons p433 .nil)))) (by decide +kernel)
private theorem row1478 : Covered 1478 1479 :=
  one (certified_pair (j:=1478) (d:=51) p35022671 p35022773 (by decide +kernel))
private theorem p389659 : Nat.Prime 389659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p643 .nil)))) (by decide +kernel)
private theorem p35069311 : Nat.Prime 35069311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (389659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p389659 .nil)))) (by decide +kernel)
private theorem p47911 : Nat.Prime 47911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p35070853 : Nat.Prime 35070853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (47911, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p47911 .nil)))) (by decide +kernel)
private theorem row1479 : Covered 1479 1480 :=
  one (certified_pair (j:=1479) (d:=771) p35069311 p35070853 (by decide +kernel))
private theorem p4389673 : Nat.Prime 4389673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p17558693 : Nat.Prime 17558693 :=
  certified_prime (a:=2) (f:=[(2, 2), (4389673, 1)]) (.cons p2 (.cons p4389673 .nil)) (by decide +kernel)
private theorem p35117387 : Nat.Prime 35117387 :=
  certified_prime (a:=2) (f:=[(2, 1), (17558693, 1)]) (.cons p2 (.cons p17558693 .nil)) (by decide +kernel)
private theorem p146323 : Nat.Prime 146323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p739 .nil)))) (by decide +kernel)
private theorem p877939 : Nat.Prime 877939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (146323, 1)]) (.cons p2 (.cons p3 (.cons p146323 .nil))) (by decide +kernel)
private theorem p35117561 : Nat.Prime 35117561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (877939, 1)]) (.cons p2 (.cons p5 (.cons p877939 .nil))) (by decide +kernel)
private theorem row1480 : Covered 1480 1481 :=
  one (certified_pair (j:=1480) (d:=87) p35117387 p35117561 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17582303 : Nat.Prime 17582303 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1), (3457, 1)]) (.cons p2 (.cons p2543 (.cons p3457 .nil))) (by decide +kernel)
private theorem p35164607 : Nat.Prime 35164607 :=
  certified_prime (a:=5) (f:=[(2, 1), (17582303, 1)]) (.cons p2 (.cons p17582303 .nil)) (by decide +kernel)
private theorem p11447 : Nat.Prime 11447 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (97, 1)]) (.cons p2 (.cons p59 (.cons p97 .nil))) (by decide +kernel)
private theorem p8791297 : Nat.Prime 8791297 :=
  certified_prime (a:=15) (f:=[(2, 8), (3, 1), (11447, 1)]) (.cons p2 (.cons p3 (.cons p11447 .nil))) (by decide +kernel)
private theorem p35165189 : Nat.Prime 35165189 :=
  certified_prime (a:=2) (f:=[(2, 2), (8791297, 1)]) (.cons p2 (.cons p8791297 .nil)) (by decide +kernel)
private theorem row1481 : Covered 1481 1482 :=
  one (certified_pair (j:=1481) (d:=291) p35164607 p35165189 (by decide +kernel))
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p58687 : Nat.Prime 58687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (9781, 1)]) (.cons p2 (.cons p3 (.cons p9781 .nil))) (by decide +kernel)
private theorem p586871 : Nat.Prime 586871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (58687, 1)]) (.cons p2 (.cons p5 (.cons p58687 .nil))) (by decide +kernel)
private theorem p1173743 : Nat.Prime 1173743 :=
  certified_prime (a:=5) (f:=[(2, 1), (586871, 1)]) (.cons p2 (.cons p586871 .nil)) (by decide +kernel)
private theorem p35212291 : Nat.Prime 35212291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1173743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1173743 .nil)))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p35212417 : Nat.Prime 35212417 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (107, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p857 .nil)))) (by decide +kernel)
private theorem row1482 : Covered 1482 1483 :=
  one (certified_pair (j:=1482) (d:=63) p35212291 p35212417 (by decide +kernel))
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p8814919 : Nat.Prime 8814919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (5119, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p5119 .nil))))) (by decide +kernel)
private theorem p35259677 : Nat.Prime 35259677 :=
  certified_prime (a:=2) (f:=[(2, 2), (8814919, 1)]) (.cons p2 (.cons p8814919 .nil)) (by decide +kernel)
private theorem p1037059 : Nat.Prime 1037059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p827 .nil))))) (by decide +kernel)
private theorem p35260007 : Nat.Prime 35260007 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1037059, 1)]) (.cons p2 (.cons p17 (.cons p1037059 .nil))) (by decide +kernel)
private theorem row1483 : Covered 1483 1484 :=
  one (certified_pair (j:=1483) (d:=165) p35259677 p35260007 (by decide +kernel))
private theorem p37561 : Nat.Prime 37561 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p35307341 : Nat.Prime 35307341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (37561, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p37561 .nil)))) (by decide +kernel)
private theorem p12251 : Nat.Prime 12251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p35307383 : Nat.Prime 35307383 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (131, 1), (12251, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p12251 .nil)))) (by decide +kernel)
private theorem row1484 : Covered 1484 1485 :=
  one (certified_pair (j:=1484) (d:=21) p35307341 p35307383 (by decide +kernel))
private theorem p24551 : Nat.Prime 24551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (491, 1)]) (.cons p2 (.cons p5 (.cons p491 .nil))) (by decide +kernel)
private theorem p49103 : Nat.Prime 49103 :=
  certified_prime (a:=5) (f:=[(2, 1), (24551, 1)]) (.cons p2 (.cons p24551 .nil)) (by decide +kernel)
private theorem p98207 : Nat.Prime 98207 :=
  certified_prime (a:=5) (f:=[(2, 1), (49103, 1)]) (.cons p2 (.cons p49103 .nil)) (by decide +kernel)
private theorem p589243 : Nat.Prime 589243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (98207, 1)]) (.cons p2 (.cons p3 (.cons p98207 .nil))) (by decide +kernel)
private theorem p35354581 : Nat.Prime 35354581 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (589243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p589243 .nil)))) (by decide +kernel)
private theorem p30851 : Nat.Prime 30851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (617, 1)]) (.cons p2 (.cons p5 (.cons p617 .nil))) (by decide +kernel)
private theorem p35355247 : Nat.Prime 35355247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (30851, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p30851 .nil)))) (by decide +kernel)
private theorem row1485 : Covered 1485 1486 :=
  one (certified_pair (j:=1485) (d:=333) p35354581 p35355247 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p87629 : Nat.Prime 87629 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1153, 1)]) (.cons p2 (.cons p19 (.cons p1153 .nil))) (by decide +kernel)
private theorem p35402117 : Nat.Prime 35402117 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (87629, 1)]) (.cons p2 (.cons p101 (.cons p87629 .nil))) (by decide +kernel)
private theorem p316097 : Nat.Prime 316097 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (449, 1)]) (.cons p2 (.cons p11 (.cons p449 .nil))) (by decide +kernel)
private theorem p2528777 : Nat.Prime 2528777 :=
  certified_prime (a:=3) (f:=[(2, 3), (316097, 1)]) (.cons p2 (.cons p316097 .nil)) (by decide +kernel)
private theorem p35402879 : Nat.Prime 35402879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2528777, 1)]) (.cons p2 (.cons p7 (.cons p2528777 .nil))) (by decide +kernel)
private theorem row1486 : Covered 1486 1487 :=
  one (certified_pair (j:=1486) (d:=381) p35402117 p35402879 (by decide +kernel))
private theorem p8862517 : Nat.Prime 8862517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (29, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p653 .nil))))) (by decide +kernel)
private theorem p35450069 : Nat.Prime 35450069 :=
  certified_prime (a:=2) (f:=[(2, 2), (8862517, 1)]) (.cons p2 (.cons p8862517 .nil)) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p35450159 : Nat.Prime 35450159 :=
  certified_prime (a:=19) (f:=[(2, 1), (41, 1), (71, 1), (6089, 1)]) (.cons p2 (.cons p41 (.cons p71 (.cons p6089 .nil)))) (by decide +kernel)
private theorem row1487 : Covered 1487 1488 :=
  one (certified_pair (j:=1487) (d:=45) p35450069 p35450159 (by decide +kernel))
private theorem p137587 : Nat.Prime 137587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p997 .nil)))) (by decide +kernel)
private theorem p35497447 : Nat.Prime 35497447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (137587, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p137587 .nil)))) (by decide +kernel)
private theorem p105649 : Nat.Prime 105649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2958173 : Nat.Prime 2958173 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (105649, 1)]) (.cons p2 (.cons p7 (.cons p105649 .nil))) (by decide +kernel)
private theorem p35498077 : Nat.Prime 35498077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2958173, 1)]) (.cons p2 (.cons p3 (.cons p2958173 .nil))) (by decide +kernel)
private theorem row1488 : Covered 1488 1489 :=
  one (certified_pair (j:=1488) (d:=315) p35497447 p35498077 (by decide +kernel))
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p35545421 : Nat.Prime 35545421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (859, 1), (2069, 1)]) (.cons p2 (.cons p5 (.cons p859 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p99289 : Nat.Prime 99289 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (7, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 .nil)))) (by decide +kernel)
private theorem p35545463 : Nat.Prime 35545463 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (99289, 1)]) (.cons p2 (.cons p179 (.cons p99289 .nil))) (by decide +kernel)
private theorem row1489 : Covered 1489 1490 :=
  one (certified_pair (j:=1489) (d:=21) p35545421 p35545463 (by decide +kernel))
private theorem p28429 : Nat.Prime 28429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p35593109 : Nat.Prime 35593109 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (28429, 1)]) (.cons p2 (.cons p313 (.cons p28429 .nil))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p35593199 : Nat.Prime 35593199 :=
  certified_prime (a:=11) (f:=[(2, 1), (2377, 1), (7487, 1)]) (.cons p2 (.cons p2377 (.cons p7487 .nil))) (by decide +kernel)
private theorem row1490 : Covered 1490 1491 :=
  one (certified_pair (j:=1490) (d:=45) p35593109 p35593199 (by decide +kernel))
private theorem p35640877 : Nat.Prime 35640877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1201, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p1201 (.cons p2473 .nil)))) (by decide +kernel)
private theorem p35640919 : Nat.Prime 35640919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (67, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p9851 .nil)))) (by decide +kernel)
private theorem row1491 : Covered 1491 1492 :=
  one (certified_pair (j:=1491) (d:=21) p35640877 p35640919 (by decide +kernel))
private theorem p35688467 : Nat.Prime 35688467 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (89, 1), (1657, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p446111 : Nat.Prime 446111 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (6373, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6373 .nil)))) (by decide +kernel)
private theorem p35688881 : Nat.Prime 35688881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (446111, 1)]) (.cons p2 (.cons p5 (.cons p446111 .nil))) (by decide +kernel)
private theorem row1492 : Covered 1492 1493 :=
  one (certified_pair (j:=1492) (d:=207) p35688467 p35688881 (by decide +kernel))
private theorem p35736353 : Nat.Prime 35736353 :=
  certified_prime (a:=5) (f:=[(2, 5), (29, 1), (97, 1), (397, 1)]) (.cons p2 (.cons p29 (.cons p97 (.cons p397 .nil)))) (by decide +kernel)
private theorem p35736611 : Nat.Prime 35736611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (173, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p173 (.cons p227 .nil)))))) (by decide +kernel)
private theorem row1493 : Covered 1493 1494 :=
  one (certified_pair (j:=1493) (d:=129) p35736353 p35736611 (by decide +kernel))
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p97771 : Nat.Prime 97771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3259 .nil)))) (by decide +kernel)
private theorem p35784187 : Nat.Prime 35784187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (97771, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p97771 .nil)))) (by decide +kernel)
private theorem p35784457 : Nat.Prime 35784457 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (17, 1), (229, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p229 (.cons p383 .nil))))) (by decide +kernel)
private theorem row1494 : Covered 1494 1495 :=
  one (certified_pair (j:=1494) (d:=135) p35784187 p35784457 (by decide +kernel))
private theorem p215851 : Nat.Prime 215851 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (1439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p35831267 : Nat.Prime 35831267 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (215851, 1)]) (.cons p2 (.cons p83 (.cons p215851 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p35833121 : Nat.Prime 35833121 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (281, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p797 .nil)))) (by decide +kernel)
private theorem row1495 : Covered 1495 1496 :=
  one (certified_pair (j:=1495) (d:=927) p35831267 p35833121 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p30253 : Nat.Prime 30253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p2521 .nil))) (by decide +kernel)
private theorem p35880059 : Nat.Prime 35880059 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1), (30253, 1)]) (.cons p2 (.cons p593 (.cons p30253 .nil))) (by decide +kernel)
private theorem p19249 : Nat.Prime 19249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p35880137 : Nat.Prime 35880137 :=
  certified_prime (a:=3) (f:=[(2, 3), (233, 1), (19249, 1)]) (.cons p2 (.cons p233 (.cons p19249 .nil))) (by decide +kernel)
private theorem row1496 : Covered 1496 1497 :=
  one (certified_pair (j:=1496) (d:=39) p35880059 p35880137 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p26263 : Nat.Prime 26263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p2993983 : Nat.Prime 2993983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (26263, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p26263 .nil)))) (by decide +kernel)
private theorem p35927797 : Nat.Prime 35927797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2993983, 1)]) (.cons p2 (.cons p3 (.cons p2993983 .nil))) (by decide +kernel)
private theorem p8147 : Nat.Prime 8147 :=
  certified_prime (a:=2) (f:=[(2, 1), (4073, 1)]) (.cons p2 (.cons p4073 .nil)) (by decide +kernel)
private theorem p35928271 : Nat.Prime 35928271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (8147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p8147 .nil))))) (by decide +kernel)
private theorem row1497 : Covered 1497 1498 :=
  one (certified_pair (j:=1497) (d:=237) p35927797 p35928271 (by decide +kernel))
private theorem p35975963 : Nat.Prime 35975963 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (47, 1), (3163, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p899401 : Nat.Prime 899401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (1499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p35976041 : Nat.Prime 35976041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (899401, 1)]) (.cons p2 (.cons p5 (.cons p899401 .nil))) (by decide +kernel)
private theorem row1498 : Covered 1498 1499 :=
  one (certified_pair (j:=1498) (d:=39) p35975963 p35976041 (by decide +kernel))
private theorem p36023987 : Nat.Prime 36023987 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (367, 1), (2887, 1)]) (.cons p2 (.cons p17 (.cons p367 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p45949 : Nat.Prime 45949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p547 .nil)))) (by decide +kernel)
private theorem p36024017 : Nat.Prime 36024017 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (45949, 1)]) (.cons p2 (.cons p7 (.cons p45949 .nil))) (by decide +kernel)
private theorem row1499 : Covered 1499 1500 :=
  one (certified_pair (j:=1499) (d:=15) p36023987 p36024017 (by decide +kernel))
private theorem p36072007 : Nat.Prime 36072007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (149, 1), (157, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p157 (.cons p257 .nil))))) (by decide +kernel)
private theorem p601201 : Nat.Prime 601201 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 2), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p36072061 : Nat.Prime 36072061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (601201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p601201 .nil)))) (by decide +kernel)
private theorem row1500 : Covered 1500 1501 :=
  one (certified_pair (j:=1500) (d:=27) p36072007 p36072061 (by decide +kernel))
private theorem p15569 : Nat.Prime 15569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p139 .nil))) (by decide +kernel)
private theorem p4515011 : Nat.Prime 4515011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (15569, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p15569 .nil)))) (by decide +kernel)
private theorem p36120089 : Nat.Prime 36120089 :=
  certified_prime (a:=3) (f:=[(2, 3), (4515011, 1)]) (.cons p2 (.cons p4515011 .nil)) (by decide +kernel)
private theorem p36120107 : Nat.Prime 36120107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (83, 1), (131, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p131 (.cons p151 .nil))))) (by decide +kernel)
private theorem row1501 : Covered 1501 1502 :=
  one (certified_pair (j:=1501) (d:=9) p36120089 p36120107 (by decide +kernel))
private theorem p3616813 : Nat.Prime 3616813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (61, 2)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p36168131 : Nat.Prime 36168131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3616813, 1)]) (.cons p2 (.cons p5 (.cons p3616813 .nil))) (by decide +kernel)
private theorem p36168257 : Nat.Prime 36168257 :=
  certified_prime (a:=3) (f:=[(2, 6), (593, 1), (953, 1)]) (.cons p2 (.cons p593 (.cons p953 .nil))) (by decide +kernel)
private theorem row1502 : Covered 1502 1503 :=
  one (certified_pair (j:=1502) (d:=63) p36168131 p36168257 (by decide +kernel))
private theorem p36216067 : Nat.Prime 36216067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (61, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p61 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p36216577 : Nat.Prime 36216577 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 2), (11, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1429 .nil)))) (by decide +kernel)
private theorem row1503 : Covered 1503 1504 :=
  one (certified_pair (j:=1503) (d:=255) p36216067 p36216577 (by decide +kernel))
private theorem p36264287 : Nat.Prime 36264287 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (277, 1), (977, 1)]) (.cons p2 (.cons p67 (.cons p277 (.cons p977 .nil)))) (by decide +kernel)
private theorem p36264677 : Nat.Prime 36264677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (811, 1), (1597, 1)]) (.cons p2 (.cons p7 (.cons p811 (.cons p1597 .nil)))) (by decide +kernel)
private theorem row1504 : Covered 1504 1505 :=
  one (certified_pair (j:=1504) (d:=195) p36264287 p36264677 (by decide +kernel))
private theorem p36312431 : Nat.Prime 36312431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (11, 1), (6737, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p6737 .nil))))) (by decide +kernel)
private theorem p36312917 : Nat.Prime 36312917 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (241, 1), (271, 1)]) (.cons p2 (.cons p139 (.cons p241 (.cons p271 .nil)))) (by decide +kernel)
private theorem row1505 : Covered 1505 1506 :=
  one (certified_pair (j:=1505) (d:=243) p36312431 p36312917 (by decide +kernel))
private theorem p356479 : Nat.Prime 356479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (53, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 (.cons p59 .nil))))) (by decide +kernel)
private theorem p36360859 : Nat.Prime 36360859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (356479, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p356479 .nil)))) (by decide +kernel)
private theorem p13649 : Nat.Prime 13649 :=
  certified_prime (a:=3) (f:=[(2, 4), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p36360937 : Nat.Prime 36360937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (37, 1), (13649, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p13649 .nil)))) (by decide +kernel)
private theorem row1506 : Covered 1506 1507 :=
  one (certified_pair (j:=1506) (d:=39) p36360859 p36360937 (by decide +kernel))
private theorem p108359 : Nat.Prime 108359 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (3187, 1)]) (.cons p2 (.cons p17 (.cons p3187 .nil))) (by decide +kernel)
private theorem p216719 : Nat.Prime 216719 :=
  certified_prime (a:=17) (f:=[(2, 1), (108359, 1)]) (.cons p2 (.cons p108359 .nil)) (by decide +kernel)
private theorem p9102199 : Nat.Prime 9102199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (216719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p216719 .nil)))) (by decide +kernel)
private theorem p36408797 : Nat.Prime 36408797 :=
  certified_prime (a:=2) (f:=[(2, 2), (9102199, 1)]) (.cons p2 (.cons p9102199 .nil)) (by decide +kernel)
private theorem p36409511 : Nat.Prime 36409511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (71, 1), (2699, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p71 (.cons p2699 .nil))))) (by decide +kernel)
private theorem row1507 : Covered 1507 1508 :=
  one (certified_pair (j:=1507) (d:=357) p36408797 p36409511 (by decide +kernel))
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p36457391 : Nat.Prime 36457391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 2), (10099, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p10099 .nil)))) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p36457493 : Nat.Prime 36457493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1459, 1), (6247, 1)]) (.cons p2 (.cons p1459 (.cons p6247 .nil))) (by decide +kernel)
private theorem row1508 : Covered 1508 1509 :=
  one (certified_pair (j:=1508) (d:=51) p36457391 p36457493 (by decide +kernel))
private theorem p19073 : Nat.Prime 19073 :=
  certified_prime (a:=3) (f:=[(2, 7), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p36505723 : Nat.Prime 36505723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (19073, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p19073 .nil))))) (by decide +kernel)
private theorem p36505801 : Nat.Prime 36505801 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 2), (17, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1193 .nil))))) (by decide +kernel)
private theorem row1509 : Covered 1509 1510 :=
  one (certified_pair (j:=1509) (d:=39) p36505723 p36505801 (by decide +kernel))
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p18443 : Nat.Prime 18443 :=
  certified_prime (a:=2) (f:=[(2, 1), (9221, 1)]) (.cons p2 (.cons p9221 .nil)) (by decide +kernel)
private theorem p36554027 : Nat.Prime 36554027 :=
  certified_prime (a:=2) (f:=[(2, 1), (991, 1), (18443, 1)]) (.cons p2 (.cons p991 (.cons p18443 .nil))) (by decide +kernel)
private theorem p36554201 : Nat.Prime 36554201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (193, 1), (947, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p947 .nil)))) (by decide +kernel)
private theorem row1510 : Covered 1510 1511 :=
  one (certified_pair (j:=1510) (d:=87) p36554027 p36554201 (by decide +kernel))
private theorem p31663 : Nat.Prime 31663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1759, 1)]) (.cons p2 (.cons p3 (.cons p1759 .nil))) (by decide +kernel)
private theorem p36602429 : Nat.Prime 36602429 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (31663, 1)]) (.cons p2 (.cons p17 (.cons p31663 .nil))) (by decide +kernel)
private theorem p36602567 : Nat.Prime 36602567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (47, 1), (389, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p47 (.cons p389 .nil)))))) (by decide +kernel)
private theorem row1511 : Covered 1511 1512 :=
  one (certified_pair (j:=1511) (d:=69) p36602429 p36602567 (by decide +kernel))
private theorem p119773 : Nat.Prime 119773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p36650539 : Nat.Prime 36650539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (119773, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p119773 .nil)))) (by decide +kernel)
private theorem p1527137 : Nat.Prime 1527137 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (3671, 1)]) (.cons p2 (.cons p13 (.cons p3671 .nil))) (by decide +kernel)
private theorem p36651289 : Nat.Prime 36651289 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (1527137, 1)]) (.cons p2 (.cons p3 (.cons p1527137 .nil))) (by decide +kernel)
private theorem row1512 : Covered 1512 1513 :=
  one (certified_pair (j:=1512) (d:=375) p36650539 p36651289 (by decide +kernel))
private theorem p36699251 : Nat.Prime 36699251 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (67, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p313 .nil))))) (by decide +kernel)
private theorem p36699473 : Nat.Prime 36699473 :=
  certified_prime (a:=3) (f:=[(2, 4), (853, 1), (2689, 1)]) (.cons p2 (.cons p853 (.cons p2689 .nil))) (by decide +kernel)
private theorem row1513 : Covered 1513 1514 :=
  one (certified_pair (j:=1513) (d:=111) p36699251 p36699473 (by decide +kernel))
private theorem p448141 : Nat.Prime 448141 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p36747563 : Nat.Prime 36747563 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (448141, 1)]) (.cons p2 (.cons p41 (.cons p448141 .nil))) (by decide +kernel)
private theorem p7013 : Nat.Prime 7013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1753, 1)]) (.cons p2 (.cons p1753 .nil)) (by decide +kernel)
private theorem p36748121 : Nat.Prime 36748121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (131, 1), (7013, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p7013 .nil)))) (by decide +kernel)
private theorem row1514 : Covered 1514 1515 :=
  one (certified_pair (j:=1514) (d:=279) p36747563 p36748121 (by decide +kernel))
private theorem p36796321 : Nat.Prime 36796321 :=
  certified_prime (a:=31) (f:=[(2, 5), (3, 2), (5, 1), (11, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p557521 : Nat.Prime 557521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p101 .nil))))) (by decide +kernel)
private theorem p36796387 : Nat.Prime 36796387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (557521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p557521 .nil)))) (by decide +kernel)
private theorem row1515 : Covered 1515 1516 :=
  one (certified_pair (j:=1515) (d:=33) p36796321 p36796387 (by decide +kernel))
private theorem p61001 : Nat.Prime 61001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p18422303 : Nat.Prime 18422303 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (61001, 1)]) (.cons p2 (.cons p151 (.cons p61001 .nil))) (by decide +kernel)
private theorem p36844607 : Nat.Prime 36844607 :=
  certified_prime (a:=5) (f:=[(2, 1), (18422303, 1)]) (.cons p2 (.cons p18422303 .nil)) (by decide +kernel)
private theorem p31873 : Nat.Prime 31873 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p36845189 : Nat.Prime 36845189 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (31873, 1)]) (.cons p2 (.cons p17 (.cons p31873 .nil))) (by decide +kernel)
private theorem row1516 : Covered 1516 1517 :=
  one (certified_pair (j:=1516) (d:=291) p36844607 p36845189 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p259813 : Nat.Prime 259813 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p36893447 : Nat.Prime 36893447 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (259813, 1)]) (.cons p2 (.cons p71 (.cons p259813 .nil))) (by decide +kernel)
private theorem p36893501 : Nat.Prime 36893501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (7, 1), (83, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p127 .nil))))) (by decide +kernel)
private theorem row1517 : Covered 1517 1518 :=
  one (certified_pair (j:=1517) (d:=27) p36893447 p36893501 (by decide +kernel))
private theorem p36942067 : Nat.Prime 36942067 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (7151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p7151 .nil))))) (by decide +kernel)
private theorem p769627 : Nat.Prime 769627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (13, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p36942097 : Nat.Prime 36942097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (769627, 1)]) (.cons p2 (.cons p3 (.cons p769627 .nil))) (by decide +kernel)
private theorem row1518 : Covered 1518 1519 :=
  one (certified_pair (j:=1518) (d:=15) p36942067 p36942097 (by decide +kernel))
private theorem p10321 : Nat.Prime 10321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p288989 : Nat.Prime 288989 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (10321, 1)]) (.cons p2 (.cons p7 (.cons p10321 .nil))) (by decide +kernel)
private theorem p36990593 : Nat.Prime 36990593 :=
  certified_prime (a:=3) (f:=[(2, 7), (288989, 1)]) (.cons p2 (.cons p288989 .nil)) (by decide +kernel)
private theorem p56909 : Nat.Prime 56909 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (347, 1)]) (.cons p2 (.cons p41 (.cons p347 .nil))) (by decide +kernel)
private theorem p36990851 : Nat.Prime 36990851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (56909, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p56909 .nil)))) (by decide +kernel)
private theorem row1519 : Covered 1519 1520 :=
  one (certified_pair (j:=1519) (d:=129) p36990593 p36990851 (by decide +kernel))
private theorem p36313 : Nat.Prime 36313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3703927 : Nat.Prime 3703927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (36313, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p36313 .nil)))) (by decide +kernel)
private theorem p37039271 : Nat.Prime 37039271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3703927, 1)]) (.cons p2 (.cons p5 (.cons p3703927 .nil))) (by decide +kernel)
private theorem p250267 : Nat.Prime 250267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p787 .nil)))) (by decide +kernel)
private theorem p37039517 : Nat.Prime 37039517 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (250267, 1)]) (.cons p2 (.cons p37 (.cons p250267 .nil))) (by decide +kernel)
private theorem row1520 : Covered 1520 1521 :=
  one (certified_pair (j:=1520) (d:=123) p37039271 p37039517 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p37088053 : Nat.Prime 37088053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (83, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 (.cons p1619 .nil))))) (by decide +kernel)
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p67927 : Nat.Prime 67927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11321, 1)]) (.cons p2 (.cons p3 (.cons p11321 .nil))) (by decide +kernel)
private theorem p37088143 : Nat.Prime 37088143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (67927, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p67927 .nil))))) (by decide +kernel)
private theorem row1521 : Covered 1521 1522 :=
  one (certified_pair (j:=1521) (d:=45) p37088053 p37088143 (by decide +kernel))
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p132631 : Nat.Prime 132631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4421 .nil)))) (by decide +kernel)
private theorem p37136681 : Nat.Prime 37136681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (132631, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p132631 .nil)))) (by decide +kernel)
private theorem p4642123 : Nat.Prime 4642123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (71, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p641 .nil))))) (by decide +kernel)
private theorem p18568493 : Nat.Prime 18568493 :=
  certified_prime (a:=2) (f:=[(2, 2), (4642123, 1)]) (.cons p2 (.cons p4642123 .nil)) (by decide +kernel)
private theorem p37136987 : Nat.Prime 37136987 :=
  certified_prime (a:=2) (f:=[(2, 1), (18568493, 1)]) (.cons p2 (.cons p18568493 .nil)) (by decide +kernel)
private theorem row1522 : Covered 1522 1523 :=
  one (certified_pair (j:=1522) (d:=153) p37136681 p37136987 (by decide +kernel))
private theorem p371851 : Nat.Prime 371851 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (37, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p67 .nil))))) (by decide +kernel)
private theorem p37185101 : Nat.Prime 37185101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (371851, 1)]) (.cons p2 (.cons p5 (.cons p371851 .nil))) (by decide +kernel)
private theorem p11527 : Nat.Prime 11527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p37186103 : Nat.Prime 37186103 :=
  certified_prime (a:=5) (f:=[(2, 1), (1613, 1), (11527, 1)]) (.cons p2 (.cons p1613 (.cons p11527 .nil))) (by decide +kernel)
private theorem row1523 : Covered 1523 1524 :=
  one (certified_pair (j:=1523) (d:=501) p37185101 p37186103 (by decide +kernel))
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p37234207 : Nat.Prime 37234207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (149, 1), (13883, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p13883 .nil)))) (by decide +kernel)
private theorem p37234597 : Nat.Prime 37234597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (79, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p79 (.cons p181 .nil)))))) (by decide +kernel)
private theorem row1524 : Covered 1524 1525 :=
  one (certified_pair (j:=1524) (d:=195) p37234207 p37234597 (by decide +kernel))
private theorem p52511 : Nat.Prime 52511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p89 .nil)))) (by decide +kernel)
private theorem p37282811 : Nat.Prime 37282811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (52511, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p52511 .nil)))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4660457 : Nat.Prime 4660457 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (4447, 1)]) (.cons p2 (.cons p131 (.cons p4447 .nil))) (by decide +kernel)
private theorem p37283657 : Nat.Prime 37283657 :=
  certified_prime (a:=3) (f:=[(2, 3), (4660457, 1)]) (.cons p2 (.cons p4660457 .nil)) (by decide +kernel)
private theorem row1525 : Covered 1525 1526 :=
  one (certified_pair (j:=1525) (d:=423) p37282811 p37283657 (by decide +kernel))
private theorem p36457 : Nat.Prime 36457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p37331969 : Nat.Prime 37331969 :=
  certified_prime (a:=3) (f:=[(2, 10), (36457, 1)]) (.cons p2 (.cons p36457 .nil)) (by decide +kernel)
private theorem p37332227 : Nat.Prime 37332227 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1), (101, 1), (137, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p101 (.cons p137 .nil))))) (by decide +kernel)
private theorem row1526 : Covered 1526 1527 :=
  one (certified_pair (j:=1526) (d:=129) p37331969 p37332227 (by decide +kernel))
private theorem p207671 : Nat.Prime 207671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (19, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p37380781 : Nat.Prime 37380781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (207671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p207671 .nil)))) (by decide +kernel)
private theorem p34421 : Nat.Prime 34421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1721, 1)]) (.cons p2 (.cons p5 (.cons p1721 .nil))) (by decide +kernel)
private theorem p37381207 : Nat.Prime 37381207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (34421, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p34421 .nil)))) (by decide +kernel)
private theorem row1527 : Covered 1527 1528 :=
  one (certified_pair (j:=1527) (d:=213) p37380781 p37381207 (by decide +kernel))
private theorem p102829 : Nat.Prime 102829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p37429757 : Nat.Prime 37429757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (102829, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p102829 .nil)))) (by decide +kernel)
private theorem p279329 : Nat.Prime 279329 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p37430087 : Nat.Prime 37430087 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (279329, 1)]) (.cons p2 (.cons p67 (.cons p279329 .nil))) (by decide +kernel)
private theorem row1528 : Covered 1528 1529 :=
  one (certified_pair (j:=1528) (d:=165) p37429757 p37430087 (by decide +kernel))
private theorem p18739361 : Nat.Prime 18739361 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (173, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p677 .nil)))) (by decide +kernel)
private theorem p37478723 : Nat.Prime 37478723 :=
  certified_prime (a:=2) (f:=[(2, 1), (18739361, 1)]) (.cons p2 (.cons p18739361 .nil)) (by decide +kernel)
private theorem p37479041 : Nat.Prime 37479041 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (157, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p373 .nil)))) (by decide +kernel)
private theorem row1529 : Covered 1529 1530 :=
  one (certified_pair (j:=1529) (d:=159) p37478723 p37479041 (by decide +kernel))
private theorem p37527151 : Nat.Prime 37527151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (47, 1), (5323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p5323 .nil))))) (by decide +kernel)
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p16547 : Nat.Prime 16547 :=
  certified_prime (a:=2) (f:=[(2, 1), (8273, 1)]) (.cons p2 (.cons p8273 .nil)) (by decide +kernel)
private theorem p37528597 : Nat.Prime 37528597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (16547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16547 .nil)))) (by decide +kernel)
private theorem row1530 : Covered 1530 1531 :=
  one (certified_pair (j:=1530) (d:=723) p37527151 p37528597 (by decide +kernel))
private theorem p9394213 : Nat.Prime 9394213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (101, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p101 (.cons p337 .nil))))) (by decide +kernel)
private theorem p37576853 : Nat.Prime 37576853 :=
  certified_prime (a:=2) (f:=[(2, 2), (9394213, 1)]) (.cons p2 (.cons p9394213 .nil)) (by decide +kernel)
private theorem p37576943 : Nat.Prime 37576943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (607, 1), (2381, 1)]) (.cons p2 (.cons p13 (.cons p607 (.cons p2381 .nil)))) (by decide +kernel)
private theorem row1531 : Covered 1531 1532 :=
  one (certified_pair (j:=1531) (d:=45) p37576853 p37576943 (by decide +kernel))
private theorem p25771 : Nat.Prime 25771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p859 .nil)))) (by decide +kernel)
private theorem p257711 : Nat.Prime 257711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (25771, 1)]) (.cons p2 (.cons p5 (.cons p25771 .nil))) (by decide +kernel)
private theorem p37625807 : Nat.Prime 37625807 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (257711, 1)]) (.cons p2 (.cons p73 (.cons p257711 .nil))) (by decide +kernel)
private theorem p22133 : Nat.Prime 22133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (503, 1)]) (.cons p2 (.cons p11 (.cons p503 .nil))) (by decide +kernel)
private theorem p37626101 : Nat.Prime 37626101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 1), (22133, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p22133 .nil)))) (by decide +kernel)
private theorem row1532 : Covered 1532 1533 :=
  one (certified_pair (j:=1532) (d:=147) p37625807 p37626101 (by decide +kernel))
private theorem p24337 : Nat.Prime 24337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p37673677 : Nat.Prime 37673677 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (43, 1), (24337, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p24337 .nil)))) (by decide +kernel)
private theorem p37676407 : Nat.Prime 37676407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (311, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p311 (.cons p331 .nil))))) (by decide +kernel)
private theorem row1533 : Covered 1533 1534 :=
  one (certified_pair (j:=1533) (d:=1365) p37673677 p37676407 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p37723817 : Nat.Prime 37723817 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (17, 1), (19, 1), (1123, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p19 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p4715563 : Nat.Prime 4715563 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (83, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p557 .nil))))) (by decide +kernel)
private theorem p18862253 : Nat.Prime 18862253 :=
  certified_prime (a:=2) (f:=[(2, 2), (4715563, 1)]) (.cons p2 (.cons p4715563 .nil)) (by decide +kernel)
private theorem p37724507 : Nat.Prime 37724507 :=
  certified_prime (a:=2) (f:=[(2, 1), (18862253, 1)]) (.cons p2 (.cons p18862253 .nil)) (by decide +kernel)
private theorem row1534 : Covered 1534 1535 :=
  one (certified_pair (j:=1534) (d:=345) p37723817 p37724507 (by decide +kernel))
private theorem p510449 : Nat.Prime 510449 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (523, 1)]) (.cons p2 (.cons p61 (.cons p523 .nil))) (by decide +kernel)
private theorem p37773227 : Nat.Prime 37773227 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (510449, 1)]) (.cons p2 (.cons p37 (.cons p510449 .nil))) (by decide +kernel)
private theorem p26981 : Nat.Prime 26981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p37773401 : Nat.Prime 37773401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (26981, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p26981 .nil)))) (by decide +kernel)
private theorem row1535 : Covered 1535 1536 :=
  one (certified_pair (j:=1535) (d:=87) p37773227 p37773401 (by decide +kernel))

theorem block1024 : Covered 1024 1536 :=
  (join (join (join (join (join (join (join (join (join row1024 row1025) (join row1026 row1027)) (join (join row1028 row1029) (join row1030 row1031))) (join (join (join row1032 row1033) (join row1034 row1035)) (join (join row1036 row1037) (join row1038 row1039)))) (join (join (join (join row1040 row1041) (join row1042 row1043)) (join (join row1044 row1045) (join row1046 row1047))) (join (join (join row1048 row1049) (join row1050 row1051)) (join (join row1052 row1053) (join row1054 row1055))))) (join (join (join (join (join row1056 row1057) (join row1058 row1059)) (join (join row1060 row1061) (join row1062 row1063))) (join (join (join row1064 row1065) (join row1066 row1067)) (join (join row1068 row1069) (join row1070 row1071)))) (join (join (join (join row1072 row1073) (join row1074 row1075)) (join (join row1076 row1077) (join row1078 row1079))) (join (join (join row1080 row1081) (join row1082 row1083)) (join (join row1084 row1085) (join row1086 row1087)))))) (join (join (join (join (join (join row1088 row1089) (join row1090 row1091)) (join (join row1092 row1093) (join row1094 row1095))) (join (join (join row1096 row1097) (join row1098 row1099)) (join (join row1100 row1101) (join row1102 row1103)))) (join (join (join (join row1104 row1105) (join row1106 row1107)) (join (join row1108 row1109) (join row1110 row1111))) (join (join (join row1112 row1113) (join row1114 row1115)) (join (join row1116 row1117) (join row1118 row1119))))) (join (join (join (join (join row1120 row1121) (join row1122 row1123)) (join (join row1124 row1125) (join row1126 row1127))) (join (join (join row1128 row1129) (join row1130 row1131)) (join (join row1132 row1133) (join row1134 row1135)))) (join (join (join (join row1136 row1137) (join row1138 row1139)) (join (join row1140 row1141) (join row1142 row1143))) (join (join (join row1144 row1145) (join row1146 row1147)) (join (join row1148 row1149) (join row1150 row1151))))))) (join (join (join (join (join (join (join row1152 row1153) (join row1154 row1155)) (join (join row1156 row1157) (join row1158 row1159))) (join (join (join row1160 row1161) (join row1162 row1163)) (join (join row1164 row1165) (join row1166 row1167)))) (join (join (join (join row1168 row1169) (join row1170 row1171)) (join (join row1172 row1173) (join row1174 row1175))) (join (join (join row1176 row1177) (join row1178 row1179)) (join (join row1180 row1181) (join row1182 row1183))))) (join (join (join (join (join row1184 row1185) (join row1186 row1187)) (join (join row1188 row1189) (join row1190 row1191))) (join (join (join row1192 row1193) (join row1194 row1195)) (join (join row1196 row1197) (join row1198 row1199)))) (join (join (join (join row1200 row1201) (join row1202 row1203)) (join (join row1204 row1205) (join row1206 row1207))) (join (join (join row1208 row1209) (join row1210 row1211)) (join (join row1212 row1213) (join row1214 row1215)))))) (join (join (join (join (join (join row1216 row1217) (join row1218 row1219)) (join (join row1220 row1221) (join row1222 row1223))) (join (join (join row1224 row1225) (join row1226 row1227)) (join (join row1228 row1229) (join row1230 row1231)))) (join (join (join (join row1232 row1233) (join row1234 row1235)) (join (join row1236 row1237) (join row1238 row1239))) (join (join (join row1240 row1241) (join row1242 row1243)) (join (join row1244 row1245) (join row1246 row1247))))) (join (join (join (join (join row1248 row1249) (join row1250 row1251)) (join (join row1252 row1253) (join row1254 row1255))) (join (join (join row1256 row1257) (join row1258 row1259)) (join (join row1260 row1261) (join row1262 row1263)))) (join (join (join (join row1264 row1265) (join row1266 row1267)) (join (join row1268 row1269) (join row1270 row1271))) (join (join (join row1272 row1273) (join row1274 row1275)) (join (join row1276 row1277) (join row1278 row1279)))))))) (join (join (join (join (join (join (join (join row1280 row1281) (join row1282 row1283)) (join (join row1284 row1285) (join row1286 row1287))) (join (join (join row1288 row1289) (join row1290 row1291)) (join (join row1292 row1293) (join row1294 row1295)))) (join (join (join (join row1296 row1297) (join row1298 row1299)) (join (join row1300 row1301) (join row1302 row1303))) (join (join (join row1304 row1305) (join row1306 row1307)) (join (join row1308 row1309) (join row1310 row1311))))) (join (join (join (join (join row1312 row1313) (join row1314 row1315)) (join (join row1316 row1317) (join row1318 row1319))) (join (join (join row1320 row1321) (join row1322 row1323)) (join (join row1324 row1325) (join row1326 row1327)))) (join (join (join (join row1328 row1329) (join row1330 row1331)) (join (join row1332 row1333) (join row1334 row1335))) (join (join (join row1336 row1337) (join row1338 row1339)) (join (join row1340 row1341) (join row1342 row1343)))))) (join (join (join (join (join (join row1344 row1345) (join row1346 row1347)) (join (join row1348 row1349) (join row1350 row1351))) (join (join (join row1352 row1353) (join row1354 row1355)) (join (join row1356 row1357) (join row1358 row1359)))) (join (join (join (join row1360 row1361) (join row1362 row1363)) (join (join row1364 row1365) (join row1366 row1367))) (join (join (join row1368 row1369) (join row1370 row1371)) (join (join row1372 row1373) (join row1374 row1375))))) (join (join (join (join (join row1376 row1377) (join row1378 row1379)) (join (join row1380 row1381) (join row1382 row1383))) (join (join (join row1384 row1385) (join row1386 row1387)) (join (join row1388 row1389) (join row1390 row1391)))) (join (join (join (join row1392 row1393) (join row1394 row1395)) (join (join row1396 row1397) (join row1398 row1399))) (join (join (join row1400 row1401) (join row1402 row1403)) (join (join row1404 row1405) (join row1406 row1407))))))) (join (join (join (join (join (join (join row1408 row1409) (join row1410 row1411)) (join (join row1412 row1413) (join row1414 row1415))) (join (join (join row1416 row1417) (join row1418 row1419)) (join (join row1420 row1421) (join row1422 row1423)))) (join (join (join (join row1424 row1425) (join row1426 row1427)) (join (join row1428 row1429) (join row1430 row1431))) (join (join (join row1432 row1433) (join row1434 row1435)) (join (join row1436 row1437) (join row1438 row1439))))) (join (join (join (join (join row1440 row1441) (join row1442 row1443)) (join (join row1444 row1445) (join row1446 row1447))) (join (join (join row1448 row1449) (join row1450 row1451)) (join (join row1452 row1453) (join row1454 row1455)))) (join (join (join (join row1456 row1457) (join row1458 row1459)) (join (join row1460 row1461) (join row1462 row1463))) (join (join (join row1464 row1465) (join row1466 row1467)) (join (join row1468 row1469) (join row1470 row1471)))))) (join (join (join (join (join (join row1472 row1473) (join row1474 row1475)) (join (join row1476 row1477) (join row1478 row1479))) (join (join (join row1480 row1481) (join row1482 row1483)) (join (join row1484 row1485) (join row1486 row1487)))) (join (join (join (join row1488 row1489) (join row1490 row1491)) (join (join row1492 row1493) (join row1494 row1495))) (join (join (join row1496 row1497) (join row1498 row1499)) (join (join row1500 row1501) (join row1502 row1503))))) (join (join (join (join (join row1504 row1505) (join row1506 row1507)) (join (join row1508 row1509) (join row1510 row1511))) (join (join (join row1512 row1513) (join row1514 row1515)) (join (join row1516 row1517) (join row1518 row1519)))) (join (join (join (join row1520 row1521) (join row1522 row1523)) (join (join row1524 row1525) (join row1526 row1527))) (join (join (join row1528 row1529) (join row1530 row1531)) (join (join row1532 row1533) (join row1534 row1535)))))))))

end Erdos470PrimePairs.Finite
