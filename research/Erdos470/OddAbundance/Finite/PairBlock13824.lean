module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p159287 : Nat.Prime 159287 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (1091, 1)]) (.cons p2 (.cons p73 (.cons p1091 .nil))) (by decide +kernel)
private theorem p20388737 : Nat.Prime 20388737 :=
  certified_prime (a:=3) (f:=[(2, 7), (159287, 1)]) (.cons p2 (.cons p159287 .nil)) (by decide +kernel)
private theorem p3058310551 : Nat.Prime 3058310551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (20388737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20388737 .nil)))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p15817 : Nat.Prime 15817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p659 .nil))) (by decide +kernel)
private theorem p3058311853 : Nat.Prime 3058311853 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (41, 1), (131, 1), (15817, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 (.cons p15817 .nil))))) (by decide +kernel)
private theorem row13824 : Covered 13824 13825 :=
  one (certified_pair (j:=13824) (d:=651) p3058310551 p3058311853 (by decide +kernel))
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p83921 : Nat.Prime 83921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p382344077 : Nat.Prime 382344077 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (67, 1), (83921, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p83921 .nil)))) (by decide +kernel)
private theorem p3058752617 : Nat.Prime 3058752617 :=
  certified_prime (a:=3) (f:=[(2, 3), (382344077, 1)]) (.cons p2 (.cons p382344077 .nil)) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4369649 : Nat.Prime 4369649 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (3457, 1)]) (.cons p2 (.cons p79 (.cons p3457 .nil))) (by decide +kernel)
private theorem p8739299 : Nat.Prime 8739299 :=
  certified_prime (a:=2) (f:=[(2, 1), (4369649, 1)]) (.cons p2 (.cons p4369649 .nil)) (by decide +kernel)
private theorem p3058754651 : Nat.Prime 3058754651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (8739299, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8739299 .nil)))) (by decide +kernel)
private theorem row13825 : Covered 13825 13826 :=
  one (certified_pair (j:=13825) (d:=1017) p3058752617 p3058754651 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p91691 : Nat.Prime 91691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p173 .nil)))) (by decide +kernel)
private theorem p183383 : Nat.Prime 183383 :=
  certified_prime (a:=5) (f:=[(2, 1), (91691, 1)]) (.cons p2 (.cons p91691 .nil)) (by decide +kernel)
private theorem p3059195207 : Nat.Prime 3059195207 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (439, 1), (183383, 1)]) (.cons p2 (.cons p19 (.cons p439 (.cons p183383 .nil)))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p1046237 : Nat.Prime 1046237 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (3583, 1)]) (.cons p2 (.cons p73 (.cons p3583 .nil))) (by decide +kernel)
private theorem p3059196989 : Nat.Prime 3059196989 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (43, 1), (1046237, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p1046237 .nil)))) (by decide +kernel)
private theorem row13826 : Covered 13826 13827 :=
  one (certified_pair (j:=13826) (d:=891) p3059195207 p3059196989 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p3059638051 : Nat.Prime 3059638051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (73, 1), (179, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 (.cons p179 (.cons p223 .nil))))))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p3541249 : Nat.Prime 3541249 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 2), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3059639137 : Nat.Prime 3059639137 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (3541249, 1)]) (.cons p2 (.cons p3 (.cons p3541249 .nil))) (by decide +kernel)
private theorem row13827 : Covered 13827 13828 :=
  one (certified_pair (j:=13827) (d:=543) p3059638051 p3059639137 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p43973 : Nat.Prime 43973 :=
  certified_prime (a:=2) (f:=[(2, 2), (10993, 1)]) (.cons p2 (.cons p10993 .nil)) (by decide +kernel)
private theorem p3060081071 : Nat.Prime 3060081071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6959, 1), (43973, 1)]) (.cons p2 (.cons p5 (.cons p6959 (.cons p43973 .nil)))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p26053 : Nat.Prime 26053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p765020293 : Nat.Prime 765020293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2447, 1), (26053, 1)]) (.cons p2 (.cons p3 (.cons p2447 (.cons p26053 .nil)))) (by decide +kernel)
private theorem p3060081173 : Nat.Prime 3060081173 :=
  certified_prime (a:=2) (f:=[(2, 2), (765020293, 1)]) (.cons p2 (.cons p765020293 .nil)) (by decide +kernel)
private theorem row13828 : Covered 13828 13829 :=
  one (certified_pair (j:=13828) (d:=51) p3060081071 p3060081173 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p342647 : Nat.Prime 342647 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (71, 1), (127, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p127 .nil)))) (by decide +kernel)
private theorem p4797059 : Nat.Prime 4797059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (342647, 1)]) (.cons p2 (.cons p7 (.cons p342647 .nil))) (by decide +kernel)
private theorem p3060523643 : Nat.Prime 3060523643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (4797059, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p4797059 .nil)))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p30593 : Nat.Prime 30593 :=
  certified_prime (a:=3) (f:=[(2, 7), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p3060523721 : Nat.Prime 3060523721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (61, 1), (30593, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p61 (.cons p30593 .nil))))) (by decide +kernel)
private theorem row13829 : Covered 13829 13830 :=
  one (certified_pair (j:=13829) (d:=39) p3060523643 p3060523721 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p1594253 : Nat.Prime 1594253 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (19, 1), (1907, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p510160961 : Nat.Prime 510160961 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (1594253, 1)]) (.cons p2 (.cons p5 (.cons p1594253 .nil))) (by decide +kernel)
private theorem p3060965767 : Nat.Prime 3060965767 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (510160961, 1)]) (.cons p2 (.cons p3 (.cons p510160961 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3060966781 : Nat.Prime 3060966781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (1301, 1), (4357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1301 (.cons p4357 .nil))))) (by decide +kernel)
private theorem row13830 : Covered 13830 13831 :=
  one (certified_pair (j:=13830) (d:=507) p3060965767 p3060966781 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p191338031 : Nat.Prime 191338031 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (317, 1), (4643, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p317 (.cons p4643 .nil))))) (by decide +kernel)
private theorem p1530704249 : Nat.Prime 1530704249 :=
  certified_prime (a:=3) (f:=[(2, 3), (191338031, 1)]) (.cons p2 (.cons p191338031 .nil)) (by decide +kernel)
private theorem p3061408499 : Nat.Prime 3061408499 :=
  certified_prime (a:=2) (f:=[(2, 1), (1530704249, 1)]) (.cons p2 (.cons p1530704249 .nil)) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p16091 : Nat.Prime 16091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1609, 1)]) (.cons p2 (.cons p5 (.cons p1609 .nil))) (by decide +kernel)
private theorem p3061409297 : Nat.Prime 3061409297 :=
  certified_prime (a:=5) (f:=[(2, 4), (11, 1), (23, 1), (47, 1), (16091, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p47 (.cons p16091 .nil))))) (by decide +kernel)
private theorem row13831 : Covered 13831 13832 :=
  one (certified_pair (j:=13831) (d:=399) p3061408499 p3061409297 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p765462847 : Nat.Prime 765462847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (211, 1), (397, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p397 (.cons p1523 .nil))))) (by decide +kernel)
private theorem p3061851389 : Nat.Prime 3061851389 :=
  certified_prime (a:=2) (f:=[(2, 2), (765462847, 1)]) (.cons p2 (.cons p765462847 .nil)) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p3653761 : Nat.Prime 3653761 :=
  certified_prime (a:=21) (f:=[(2, 7), (3, 1), (5, 1), (11, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p173 .nil))))) (by decide +kernel)
private theorem p3061851719 : Nat.Prime 3061851719 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1), (3653761, 1)]) (.cons p2 (.cons p419 (.cons p3653761 .nil))) (by decide +kernel)
private theorem row13832 : Covered 13832 13833 :=
  one (certified_pair (j:=13832) (d:=165) p3061851389 p3061851719 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p20415293 : Nat.Prime 20415293 :=
  certified_prime (a:=2) (f:=[(2, 2), (1301, 1), (3923, 1)]) (.cons p2 (.cons p1301 (.cons p3923 .nil))) (by decide +kernel)
private theorem p3062293951 : Nat.Prime 3062293951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (20415293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20415293 .nil)))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p3062294533 : Nat.Prime 3062294533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (601, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p601 (.cons p4289 .nil))))) (by decide +kernel)
private theorem row13833 : Covered 13833 13834 :=
  one (certified_pair (j:=13833) (d:=291) p3062293951 p3062294533 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p3062736821 : Nat.Prime 3062736821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (503, 1), (2129, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p503 (.cons p2129 .nil)))))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p90080503 : Nat.Prime 90080503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (3041, 1), (4937, 1)]) (.cons p2 (.cons p3 (.cons p3041 (.cons p4937 .nil)))) (by decide +kernel)
private theorem p3062737103 : Nat.Prime 3062737103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (90080503, 1)]) (.cons p2 (.cons p17 (.cons p90080503 .nil))) (by decide +kernel)
private theorem row13834 : Covered 13834 13835 :=
  one (certified_pair (j:=13834) (d:=141) p3062736821 p3062737103 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3063179309 : Nat.Prime 3063179309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (101, 1), (107, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p101 (.cons p107 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1531590059 : Nat.Prime 1531590059 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (2417, 1), (3137, 1)]) (.cons p2 (.cons p101 (.cons p2417 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p3063180119 : Nat.Prime 3063180119 :=
  certified_prime (a:=17) (f:=[(2, 1), (1531590059, 1)]) (.cons p2 (.cons p1531590059 .nil)) (by decide +kernel)
private theorem row13835 : Covered 13835 13836 :=
  one (certified_pair (j:=13835) (d:=405) p3063179309 p3063180119 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p410453 : Nat.Prime 410453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (107, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p137 .nil)))) (by decide +kernel)
private theorem p3063621193 : Nat.Prime 3063621193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (311, 1), (410453, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p410453 .nil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p3063623803 : Nat.Prime 3063623803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (3989, 1), (6737, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3989 (.cons p6737 .nil))))) (by decide +kernel)
private theorem row13836 : Covered 13836 13837 :=
  one (certified_pair (j:=13836) (d:=1305) p3063621193 p3063623803 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p875447 : Nat.Prime 875447 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (13, 1), (3061, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3061 .nil)))) (by decide +kernel)
private theorem p3064064501 : Nat.Prime 3064064501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (875447, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p875447 .nil)))) (by decide +kernel)
private theorem p3764209 : Nat.Prime 3764209 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p659 .nil))))) (by decide +kernel)
private theorem p3064066127 : Nat.Prime 3064066127 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (37, 1), (3764209, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p3764209 .nil)))) (by decide +kernel)
private theorem row13837 : Covered 13837 13838 :=
  one (certified_pair (j:=13837) (d:=813) p3064064501 p3064066127 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p1141769 : Nat.Prime 1141769 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (59, 2)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p3064507997 : Nat.Prime 3064507997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (61, 1), (1141769, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p1141769 .nil)))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p446461 : Nat.Prime 446461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1063 .nil))))) (by decide +kernel)
private theorem p139295833 : Nat.Prime 139295833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (446461, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p446461 .nil)))) (by decide +kernel)
private theorem p3064508327 : Nat.Prime 3064508327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (139295833, 1)]) (.cons p2 (.cons p11 (.cons p139295833 .nil))) (by decide +kernel)
private theorem row13838 : Covered 13838 13839 :=
  one (certified_pair (j:=13838) (d:=165) p3064507997 p3064508327 (by decide +kernel))
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p255412571 : Nat.Prime 255412571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (47, 1), (2677, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p47 (.cons p2677 .nil)))))) (by decide +kernel)
private theorem p3064950853 : Nat.Prime 3064950853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (255412571, 1)]) (.cons p2 (.cons p3 (.cons p255412571 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p13441 : Nat.Prime 13441 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3064951231 : Nat.Prime 3064951231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (691, 1), (13441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p691 (.cons p13441 .nil)))))) (by decide +kernel)
private theorem row13839 : Covered 13839 13840 :=
  one (certified_pair (j:=13839) (d:=189) p3064950853 p3064951231 (by decide +kernel))
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p14737469 : Nat.Prime 14737469 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (14009, 1)]) (.cons p2 (.cons p263 (.cons p14009 .nil))) (by decide +kernel)
private theorem p117899753 : Nat.Prime 117899753 :=
  certified_prime (a:=3) (f:=[(2, 3), (14737469, 1)]) (.cons p2 (.cons p14737469 .nil)) (by decide +kernel)
private theorem p3065393579 : Nat.Prime 3065393579 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (117899753, 1)]) (.cons p2 (.cons p13 (.cons p117899753 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p174091 : Nat.Prime 174091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p829 .nil))))) (by decide +kernel)
private theorem p3065394329 : Nat.Prime 3065394329 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (71, 1), (174091, 1)]) (.cons p2 (.cons p31 (.cons p71 (.cons p174091 .nil)))) (by decide +kernel)
private theorem row13840 : Covered 13840 13841 :=
  one (certified_pair (j:=13840) (d:=375) p3065393579 p3065394329 (by decide +kernel))
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p198719 : Nat.Prime 198719 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (7643, 1)]) (.cons p2 (.cons p13 (.cons p7643 .nil))) (by decide +kernel)
private theorem p3065836733 : Nat.Prime 3065836733 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (29, 1), (198719, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p198719 .nil))))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p18169 : Nat.Prime 18169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p1532918531 : Nat.Prime 1532918531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (59, 1), (18169, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p59 (.cons p18169 .nil)))))) (by decide +kernel)
private theorem p3065837063 : Nat.Prime 3065837063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1532918531, 1)]) (.cons p2 (.cons p1532918531 .nil)) (by decide +kernel)
private theorem row13841 : Covered 13841 13842 :=
  one (certified_pair (j:=13841) (d:=165) p3065836733 p3065837063 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p18927653 : Nat.Prime 18927653 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (83, 1), (1213, 1)]) (.cons p2 (.cons p47 (.cons p83 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p3066279787 : Nat.Prime 3066279787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (18927653, 1)]) (.cons p2 (.cons p3 (.cons p18927653 .nil))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p1110971 : Nat.Prime 1110971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p269 .nil))))) (by decide +kernel)
private theorem p3066279961 : Nat.Prime 3066279961 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (1110971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1110971 .nil))))) (by decide +kernel)
private theorem row13842 : Covered 13842 13843 :=
  one (certified_pair (j:=13842) (d:=87) p3066279787 p3066279961 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p65951 : Nat.Prime 65951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (1319, 1)]) (.cons p2 (.cons p5 (.cons p1319 .nil))) (by decide +kernel)
private theorem p9892651 : Nat.Prime 9892651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (65951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p65951 .nil)))) (by decide +kernel)
private theorem p3066721811 : Nat.Prime 3066721811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (9892651, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p9892651 .nil)))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p8333489 : Nat.Prime 8333489 :=
  certified_prime (a:=3) (f:=[(2, 4), (701, 1), (743, 1)]) (.cons p2 (.cons p701 (.cons p743 .nil))) (by decide +kernel)
private theorem p3066723953 : Nat.Prime 3066723953 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (8333489, 1)]) (.cons p2 (.cons p23 (.cons p8333489 .nil))) (by decide +kernel)
private theorem row13843 : Covered 13843 13844 :=
  one (certified_pair (j:=13843) (d:=1071) p3066721811 p3066723953 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p180847 : Nat.Prime 180847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (17, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p197 .nil)))) (by decide +kernel)
private theorem p3067165121 : Nat.Prime 3067165121 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (53, 1), (180847, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p180847 .nil)))) (by decide +kernel)
private theorem p26597 : Nat.Prime 26597 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (109, 1)]) (.cons p2 (.cons p61 (.cons p109 .nil))) (by decide +kernel)
private theorem p4947043 : Nat.Prime 4947043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (26597, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p26597 .nil)))) (by decide +kernel)
private theorem p49470431 : Nat.Prime 49470431 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (4947043, 1)]) (.cons p2 (.cons p5 (.cons p4947043 .nil))) (by decide +kernel)
private theorem p3067166723 : Nat.Prime 3067166723 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (49470431, 1)]) (.cons p2 (.cons p31 (.cons p49470431 .nil))) (by decide +kernel)
private theorem row13844 : Covered 13844 13845 :=
  one (certified_pair (j:=13844) (d:=801) p3067165121 p3067166723 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p102253633 : Nat.Prime 102253633 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (13, 1), (71, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p577 .nil))))) (by decide +kernel)
private theorem p3067608991 : Nat.Prime 3067608991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (102253633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p102253633 .nil)))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3067608997 : Nat.Prime 3067608997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (17, 2), (181, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p181 .nil)))) (by decide +kernel)
private theorem row13845 : Covered 13845 13846 :=
  one (certified_pair (j:=13845) (d:=3) p3067608991 p3067608997 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p219146567 : Nat.Prime 219146567 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (157, 1), (5021, 1)]) (.cons p2 (.cons p139 (.cons p157 (.cons p5021 .nil)))) (by decide +kernel)
private theorem p3068051939 : Nat.Prime 3068051939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (219146567, 1)]) (.cons p2 (.cons p7 (.cons p219146567 .nil))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8839 : Nat.Prime 8839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p10847 : Nat.Prime 10847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3068052257 : Nat.Prime 3068052257 :=
  certified_prime (a:=3) (f:=[(2, 5), (8839, 1), (10847, 1)]) (.cons p2 (.cons p8839 (.cons p10847 .nil))) (by decide +kernel)
private theorem row13846 : Covered 13846 13847 :=
  one (certified_pair (j:=13846) (d:=159) p3068051939 p3068052257 (by decide +kernel))
private theorem p28201 : Nat.Prime 28201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3068494409 : Nat.Prime 3068494409 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (67, 1), (28201, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p67 (.cons p28201 .nil))))) (by decide +kernel)
private theorem p1534248029 : Nat.Prime 1534248029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (53, 1), (83, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p53 (.cons p83 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p3068496059 : Nat.Prime 3068496059 :=
  certified_prime (a:=2) (f:=[(2, 1), (1534248029, 1)]) (.cons p2 (.cons p1534248029 .nil)) (by decide +kernel)
private theorem row13847 : Covered 13847 13848 :=
  one (certified_pair (j:=13847) (d:=825) p3068494409 p3068496059 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p555967 : Nat.Prime 555967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p461 .nil)))) (by decide +kernel)
private theorem p3068937841 : Nat.Prime 3068937841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (555967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p555967 .nil))))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p585899 : Nat.Prime 585899 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (4013, 1)]) (.cons p2 (.cons p73 (.cons p4013 .nil))) (by decide +kernel)
private theorem p3068938963 : Nat.Prime 3068938963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (97, 1), (585899, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p585899 .nil)))) (by decide +kernel)
private theorem row13848 : Covered 13848 13849 :=
  one (certified_pair (j:=13848) (d:=561) p3068937841 p3068938963 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p24371 : Nat.Prime 24371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2437, 1)]) (.cons p2 (.cons p5 (.cons p2437 .nil))) (by decide +kernel)
private theorem p16864733 : Nat.Prime 16864733 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (24371, 1)]) (.cons p2 (.cons p173 (.cons p24371 .nil))) (by decide +kernel)
private theorem p3069381407 : Nat.Prime 3069381407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (16864733, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p16864733 .nil)))) (by decide +kernel)
private theorem p44281 : Nat.Prime 44281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3069381797 : Nat.Prime 3069381797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (31, 1), (43, 1), (44281, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p43 (.cons p44281 .nil))))) (by decide +kernel)
private theorem row13849 : Covered 13849 13850 :=
  one (certified_pair (j:=13849) (d:=195) p3069381407 p3069381797 (by decide +kernel))
private theorem p1182521 : Nat.Prime 1182521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1534912259 : Nat.Prime 1534912259 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (1182521, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p1182521 .nil)))) (by decide +kernel)
private theorem p3069824519 : Nat.Prime 3069824519 :=
  certified_prime (a:=11) (f:=[(2, 1), (1534912259, 1)]) (.cons p2 (.cons p1534912259 .nil)) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p59035099 : Nat.Prime 59035099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (503, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p503 (.cons p631 .nil))))) (by decide +kernel)
private theorem p3069825149 : Nat.Prime 3069825149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (59035099, 1)]) (.cons p2 (.cons p13 (.cons p59035099 .nil))) (by decide +kernel)
private theorem row13850 : Covered 13850 13851 :=
  one (certified_pair (j:=13850) (d:=315) p3069824519 p3069825149 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3070267933 : Nat.Prime 3070267933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (193, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p193 (.cons p2689 .nil)))))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p15971 : Nat.Prime 15971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p1597 .nil))) (by decide +kernel)
private theorem p958261 : Nat.Prime 958261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (15971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15971 .nil)))) (by decide +kernel)
private theorem p170570459 : Nat.Prime 170570459 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (958261, 1)]) (.cons p2 (.cons p89 (.cons p958261 .nil))) (by decide +kernel)
private theorem p3070268263 : Nat.Prime 3070268263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (170570459, 1)]) (.cons p2 (.cons p3 (.cons p170570459 .nil))) (by decide +kernel)
private theorem row13851 : Covered 13851 13852 :=
  one (certified_pair (j:=13851) (d:=165) p3070267933 p3070268263 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p3070710809 : Nat.Prime 3070710809 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 2), (71, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p71 (.cons p359 .nil))))) (by decide +kernel)
private theorem p32309 : Nat.Prime 32309 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (197, 1)]) (.cons p2 (.cons p41 (.cons p197 .nil))) (by decide +kernel)
private theorem p47521 : Nat.Prime 47521 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3070711979 : Nat.Prime 3070711979 :=
  certified_prime (a:=2) (f:=[(2, 1), (32309, 1), (47521, 1)]) (.cons p2 (.cons p32309 (.cons p47521 .nil))) (by decide +kernel)
private theorem row13852 : Covered 13852 13853 :=
  one (certified_pair (j:=13852) (d:=585) p3070710809 p3070711979 (by decide +kernel))
private theorem p13913 : Nat.Prime 13913 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (47, 1)]) (.cons p2 (.cons p37 (.cons p47 .nil))) (by decide +kernel)
private theorem p27827 : Nat.Prime 27827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13913, 1)]) (.cons p2 (.cons p13913 .nil)) (by decide +kernel)
private theorem p3071154683 : Nat.Prime 3071154683 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (397, 1), (27827, 1)]) (.cons p2 (.cons p139 (.cons p397 (.cons p27827 .nil)))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p76778869 : Nat.Prime 76778869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (163, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p163 (.cons p2309 .nil))))) (by decide +kernel)
private theorem p3071154761 : Nat.Prime 3071154761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (76778869, 1)]) (.cons p2 (.cons p5 (.cons p76778869 .nil))) (by decide +kernel)
private theorem row13853 : Covered 13853 13854 :=
  one (certified_pair (j:=13853) (d:=39) p3071154683 p3071154761 (by decide +kernel))
private theorem p85322161 : Nat.Prime 85322161 :=
  certified_prime (a:=41) (f:=[(2, 4), (3, 6), (5, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p3071597797 : Nat.Prime 3071597797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (85322161, 1)]) (.cons p2 (.cons p3 (.cons p85322161 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p595271 : Nat.Prime 595271 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p241 .nil))))) (by decide +kernel)
private theorem p511933061 : Nat.Prime 511933061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (595271, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p595271 .nil)))) (by decide +kernel)
private theorem p3071598367 : Nat.Prime 3071598367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (511933061, 1)]) (.cons p2 (.cons p3 (.cons p511933061 .nil))) (by decide +kernel)
private theorem row13854 : Covered 13854 13855 :=
  one (certified_pair (j:=13854) (d:=285) p3071597797 p3071598367 (by decide +kernel))
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p416153 : Nat.Prime 416153 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (4729, 1)]) (.cons p2 (.cons p11 (.cons p4729 .nil))) (by decide +kernel)
private theorem p3072041447 : Nat.Prime 3072041447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3691, 1), (416153, 1)]) (.cons p2 (.cons p3691 (.cons p416153 .nil))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p3072041501 : Nat.Prime 3072041501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (11, 1), (59, 1), (9467, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 (.cons p9467 .nil))))) (by decide +kernel)
private theorem row13855 : Covered 13855 13856 :=
  one (certified_pair (j:=13855) (d:=27) p3072041447 p3072041501 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2110223 : Nat.Prime 2110223 :=
  certified_prime (a:=5) (f:=[(2, 1), (811, 1), (1301, 1)]) (.cons p2 (.cons p811 (.cons p1301 .nil))) (by decide +kernel)
private theorem p219463193 : Nat.Prime 219463193 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (2110223, 1)]) (.cons p2 (.cons p13 (.cons p2110223 .nil))) (by decide +kernel)
private theorem p3072484703 : Nat.Prime 3072484703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (219463193, 1)]) (.cons p2 (.cons p7 (.cons p219463193 .nil))) (by decide +kernel)
private theorem p12923 : Nat.Prime 12923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p25847 : Nat.Prime 25847 :=
  certified_prime (a:=5) (f:=[(2, 1), (12923, 1)]) (.cons p2 (.cons p12923 .nil)) (by decide +kernel)
private theorem p6048199 : Nat.Prime 6048199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (25847, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p25847 .nil)))) (by decide +kernel)
private theorem p3072485093 : Nat.Prime 3072485093 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (6048199, 1)]) (.cons p2 (.cons p127 (.cons p6048199 .nil))) (by decide +kernel)
private theorem row13856 : Covered 13856 13857 :=
  one (certified_pair (j:=13856) (d:=195) p3072484703 p3072485093 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3072928249 : Nat.Prime 3072928249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (23, 1), (349, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p349 (.cons p409 .nil)))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p23279761 : Nat.Prime 23279761 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p512154743 : Nat.Prime 512154743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23279761, 1)]) (.cons p2 (.cons p11 (.cons p23279761 .nil))) (by decide +kernel)
private theorem p3072928459 : Nat.Prime 3072928459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (512154743, 1)]) (.cons p2 (.cons p3 (.cons p512154743 .nil))) (by decide +kernel)
private theorem row13857 : Covered 13857 13858 :=
  one (certified_pair (j:=13857) (d:=105) p3072928249 p3072928459 (by decide +kernel))
private theorem p10369 : Nat.Prime 10369 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p307337161 : Nat.Prime 307337161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (19, 1), (10369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p10369 .nil)))))) (by decide +kernel)
private theorem p3073371611 : Nat.Prime 3073371611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (307337161, 1)]) (.cons p2 (.cons p5 (.cons p307337161 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p20011 : Nat.Prime 20011 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1160639 : Nat.Prime 1160639 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (20011, 1)]) (.cons p2 (.cons p29 (.cons p20011 .nil))) (by decide +kernel)
private theorem p3073372073 : Nat.Prime 3073372073 :=
  certified_prime (a:=3) (f:=[(2, 3), (331, 1), (1160639, 1)]) (.cons p2 (.cons p331 (.cons p1160639 .nil))) (by decide +kernel)
private theorem row13858 : Covered 13858 13859 :=
  one (certified_pair (j:=13858) (d:=231) p3073371611 p3073372073 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10384511 : Nat.Prime 10384511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (409, 1), (2539, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p3073815257 : Nat.Prime 3073815257 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (10384511, 1)]) (.cons p2 (.cons p37 (.cons p10384511 .nil))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p3073815467 : Nat.Prime 3073815467 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (1049, 1), (9833, 1)]) (.cons p2 (.cons p149 (.cons p1049 (.cons p9833 .nil)))) (by decide +kernel)
private theorem row13859 : Covered 13859 13860 :=
  one (certified_pair (j:=13859) (d:=105) p3073815257 p3073815467 (by decide +kernel))
private theorem p1240621 : Nat.Prime 1240621 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p3074258839 : Nat.Prime 3074258839 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (1240621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p1240621 .nil))))) (by decide +kernel)
private theorem p1674433 : Nat.Prime 1674433 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 4), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3074258989 : Nat.Prime 3074258989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (1674433, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1674433 .nil)))) (by decide +kernel)
private theorem row13860 : Covered 13860 13861 :=
  one (certified_pair (j:=13860) (d:=75) p3074258839 p3074258989 (by decide +kernel))
private theorem p2687677 : Nat.Prime 2687677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p3074702489 : Nat.Prime 3074702489 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (2687677, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p2687677 .nil)))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p9374093 : Nat.Prime 9374093 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (13, 2), (283, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1537351253 : Nat.Prime 1537351253 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (9374093, 1)]) (.cons p2 (.cons p41 (.cons p9374093 .nil))) (by decide +kernel)
private theorem p3074702507 : Nat.Prime 3074702507 :=
  certified_prime (a:=2) (f:=[(2, 1), (1537351253, 1)]) (.cons p2 (.cons p1537351253 .nil)) (by decide +kernel)
private theorem row13861 : Covered 13861 13862 :=
  one (certified_pair (j:=13861) (d:=9) p3074702489 p3074702507 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p83591 : Nat.Prime 83591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (643, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p643 .nil)))) (by decide +kernel)
private theorem p3075145709 : Nat.Prime 3075145709 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (541, 1), (83591, 1)]) (.cons p2 (.cons p17 (.cons p541 (.cons p83591 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p223063 : Nat.Prime 223063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p113 .nil))))) (by decide +kernel)
private theorem p3075146519 : Nat.Prime 3075146519 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (113, 1), (223063, 1)]) (.cons p2 (.cons p61 (.cons p113 (.cons p223063 .nil)))) (by decide +kernel)
private theorem row13862 : Covered 13862 13863 :=
  one (certified_pair (j:=13862) (d:=405) p3075145709 p3075146519 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p34019 : Nat.Prime 34019 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (233, 1)]) (.cons p2 (.cons p73 (.cons p233 .nil))) (by decide +kernel)
private theorem p3075589753 : Nat.Prime 3075589753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (3767, 1), (34019, 1)]) (.cons p2 (.cons p3 (.cons p3767 (.cons p34019 .nil)))) (by decide +kernel)
private theorem p9319969 : Nat.Prime 9319969 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (7, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p67 .nil))))) (by decide +kernel)
private theorem p3075589771 : Nat.Prime 3075589771 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (9319969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p9319969 .nil))))) (by decide +kernel)
private theorem row13863 : Covered 13863 13864 :=
  one (certified_pair (j:=13863) (d:=9) p3075589753 p3075589771 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2261789 : Nat.Prime 2261789 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (3469, 1)]) (.cons p2 (.cons p163 (.cons p3469 .nil))) (by decide +kernel)
private theorem p18094313 : Nat.Prime 18094313 :=
  certified_prime (a:=3) (f:=[(2, 3), (2261789, 1)]) (.cons p2 (.cons p2261789 .nil)) (by decide +kernel)
private theorem p3076033211 : Nat.Prime 3076033211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (18094313, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p18094313 .nil)))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p24547 : Nat.Prime 24547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4091, 1)]) (.cons p2 (.cons p3 (.cons p4091 .nil))) (by decide +kernel)
private theorem p384504209 : Nat.Prime 384504209 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (89, 1), (24547, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p24547 .nil)))) (by decide +kernel)
private theorem p3076033673 : Nat.Prime 3076033673 :=
  certified_prime (a:=3) (f:=[(2, 3), (384504209, 1)]) (.cons p2 (.cons p384504209 .nil)) (by decide +kernel)
private theorem row13864 : Covered 13864 13865 :=
  one (certified_pair (j:=13864) (d:=231) p3076033211 p3076033673 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p3076477067 : Nat.Prime 3076477067 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (41, 1), (359, 1), (8039, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p359 (.cons p8039 .nil))))) (by decide +kernel)
private theorem p37573 : Nat.Prime 37573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p3076477241 : Nat.Prime 3076477241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (89, 1), (37573, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p89 (.cons p37573 .nil))))) (by decide +kernel)
private theorem row13865 : Covered 13865 13866 :=
  one (certified_pair (j:=13865) (d:=87) p3076477067 p3076477241 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p3076920643 : Nat.Prime 3076920643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (61, 1), (193, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 (.cons p193 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p5341877 : Nat.Prime 5341877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (4621, 1)]) (.cons p2 (.cons p17 (.cons p4621 .nil))) (by decide +kernel)
private theorem p3076921153 : Nat.Prime 3076921153 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (5341877, 1)]) (.cons p2 (.cons p3 (.cons p5341877 .nil))) (by decide +kernel)
private theorem row13866 : Covered 13866 13867 :=
  one (certified_pair (j:=13866) (d:=255) p3076920643 p3076921153 (by decide +kernel))
private theorem p38467057 : Nat.Prime 38467057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p59 .nil))))) (by decide +kernel)
private theorem p384670571 : Nat.Prime 384670571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (38467057, 1)]) (.cons p2 (.cons p5 (.cons p38467057 .nil))) (by decide +kernel)
private theorem p3077364569 : Nat.Prime 3077364569 :=
  certified_prime (a:=3) (f:=[(2, 3), (384670571, 1)]) (.cons p2 (.cons p384670571 .nil)) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p51473 : Nat.Prime 51473 :=
  certified_prime (a:=3) (f:=[(2, 4), (3217, 1)]) (.cons p2 (.cons p3217 .nil)) (by decide +kernel)
private theorem p3077364779 : Nat.Prime 3077364779 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (179, 1), (51473, 1)]) (.cons p2 (.cons p167 (.cons p179 (.cons p51473 .nil)))) (by decide +kernel)
private theorem row13867 : Covered 13867 13868 :=
  one (certified_pair (j:=13867) (d:=105) p3077364569 p3077364779 (by decide +kernel))
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p16547 : Nat.Prime 16547 :=
  certified_prime (a:=2) (f:=[(2, 1), (8273, 1)]) (.cons p2 (.cons p8273 .nil)) (by decide +kernel)
private theorem p219843443 : Nat.Prime 219843443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (73, 1), (16547, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p73 (.cons p16547 .nil))))) (by decide +kernel)
private theorem p3077808203 : Nat.Prime 3077808203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (219843443, 1)]) (.cons p2 (.cons p7 (.cons p219843443 .nil))) (by decide +kernel)
private theorem p986477 : Nat.Prime 986477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1), (163, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p163 .nil)))) (by decide +kernel)
private theorem p5918863 : Nat.Prime 5918863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (986477, 1)]) (.cons p2 (.cons p3 (.cons p986477 .nil))) (by decide +kernel)
private theorem p3077808761 : Nat.Prime 3077808761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (5918863, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p5918863 .nil)))) (by decide +kernel)
private theorem row13868 : Covered 13868 13869 :=
  one (certified_pair (j:=13868) (d:=279) p3077808203 p3077808761 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p3857459 : Nat.Prime 3857459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (67, 1), (2617, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p2617 .nil)))) (by decide +kernel)
private theorem p3078252283 : Nat.Prime 3078252283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (3857459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p3857459 .nil))))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p25373 : Nat.Prime 25373 :=
  certified_prime (a:=2) (f:=[(2, 2), (6343, 1)]) (.cons p2 (.cons p6343 .nil)) (by decide +kernel)
private theorem p3078252361 : Nat.Prime 3078252361 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (337, 1), (25373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 (.cons p25373 .nil))))) (by decide +kernel)
private theorem row13869 : Covered 13869 13870 :=
  one (certified_pair (j:=13869) (d:=39) p3078252283 p3078252361 (by decide +kernel))
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p66523 : Nat.Prime 66523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11087, 1)]) (.cons p2 (.cons p3 (.cons p11087 .nil))) (by decide +kernel)
private theorem p266093 : Nat.Prime 266093 :=
  certified_prime (a:=2) (f:=[(2, 2), (66523, 1)]) (.cons p2 (.cons p66523 .nil)) (by decide +kernel)
private theorem p3078696011 : Nat.Prime 3078696011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (89, 1), (266093, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p89 (.cons p266093 .nil))))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1895749 : Nat.Prime 1895749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (239, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p661 .nil)))) (by decide +kernel)
private theorem p3078696377 : Nat.Prime 3078696377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (1895749, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1895749 .nil)))) (by decide +kernel)
private theorem row13870 : Covered 13870 13871 :=
  one (certified_pair (j:=13870) (d:=183) p3078696011 p3078696377 (by decide +kernel))
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p17495113 : Nat.Prime 17495113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1), (6451, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p6451 .nil)))) (by decide +kernel)
private theorem p69980453 : Nat.Prime 69980453 :=
  certified_prime (a:=2) (f:=[(2, 2), (17495113, 1)]) (.cons p2 (.cons p17495113 .nil)) (by decide +kernel)
private theorem p3079139933 : Nat.Prime 3079139933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (69980453, 1)]) (.cons p2 (.cons p11 (.cons p69980453 .nil))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p9643 : Nat.Prime 9643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p57859 : Nat.Prime 57859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9643, 1)]) (.cons p2 (.cons p3 (.cons p9643 .nil))) (by decide +kernel)
private theorem p3079140263 : Nat.Prime 3079140263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (59, 1), (57859, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p59 (.cons p57859 .nil))))) (by decide +kernel)
private theorem row13871 : Covered 13871 13872 :=
  one (certified_pair (j:=13871) (d:=165) p3079139933 p3079140263 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p1425733 : Nat.Prime 1425733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1543 .nil))))) (by decide +kernel)
private theorem p3079583281 : Nat.Prime 3079583281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (1425733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1425733 .nil)))) (by decide +kernel)
private theorem p4277201 : Nat.Prime 4277201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (17, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p51326413 : Nat.Prime 51326413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4277201, 1)]) (.cons p2 (.cons p3 (.cons p4277201 .nil))) (by decide +kernel)
private theorem p513264131 : Nat.Prime 513264131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (51326413, 1)]) (.cons p2 (.cons p5 (.cons p51326413 .nil))) (by decide +kernel)
private theorem p3079584787 : Nat.Prime 3079584787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (513264131, 1)]) (.cons p2 (.cons p3 (.cons p513264131 .nil))) (by decide +kernel)
private theorem row13872 : Covered 13872 13873 :=
  one (certified_pair (j:=13872) (d:=753) p3079583281 p3079584787 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p8555633 : Nat.Prime 8555633 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (67, 1), (347, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p347 .nil)))) (by decide +kernel)
private theorem p308002789 : Nat.Prime 308002789 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (8555633, 1)]) (.cons p2 (.cons p3 (.cons p8555633 .nil))) (by decide +kernel)
private theorem p3080027891 : Nat.Prime 3080027891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (308002789, 1)]) (.cons p2 (.cons p5 (.cons p308002789 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p27583 : Nat.Prime 27583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p4597 .nil))) (by decide +kernel)
private theorem p3080028113 : Nat.Prime 3080028113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (997, 1), (27583, 1)]) (.cons p2 (.cons p7 (.cons p997 (.cons p27583 .nil)))) (by decide +kernel)
private theorem row13873 : Covered 13873 13874 :=
  one (certified_pair (j:=13873) (d:=111) p3080027891 p3080028113 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p61837 : Nat.Prime 61837 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5153, 1)]) (.cons p2 (.cons p3 (.cons p5153 .nil))) (by decide +kernel)
private theorem p3080471993 : Nat.Prime 3080471993 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (479, 1), (61837, 1)]) (.cons p2 (.cons p13 (.cons p479 (.cons p61837 .nil)))) (by decide +kernel)
private theorem p67807 : Nat.Prime 67807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3767, 1)]) (.cons p2 (.cons p3 (.cons p3767 .nil))) (by decide +kernel)
private theorem p3080472011 : Nat.Prime 3080472011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (59, 1), (67807, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p59 (.cons p67807 .nil)))))) (by decide +kernel)
private theorem row13874 : Covered 13874 13875 :=
  one (certified_pair (j:=13874) (d:=9) p3080471993 p3080472011 (by decide +kernel))
private theorem p32092867 : Nat.Prime 32092867 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (23, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p67 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p513485873 : Nat.Prime 513485873 :=
  certified_prime (a:=3) (f:=[(2, 4), (32092867, 1)]) (.cons p2 (.cons p32092867 .nil)) (by decide +kernel)
private theorem p3080915239 : Nat.Prime 3080915239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (513485873, 1)]) (.cons p2 (.cons p3 (.cons p513485873 .nil))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3080916829 : Nat.Prime 3080916829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (109, 1), (137, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p137 (.cons p521 .nil)))))) (by decide +kernel)
private theorem row13875 : Covered 13875 13876 :=
  one (certified_pair (j:=13875) (d:=795) p3080915239 p3080916829 (by decide +kernel))
private theorem p38333 : Nat.Prime 38333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 2)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p3081359873 : Nat.Prime 3081359873 :=
  certified_prime (a:=3) (f:=[(2, 9), (157, 1), (38333, 1)]) (.cons p2 (.cons p157 (.cons p38333 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p29069437 : Nat.Prime 29069437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (191, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p191 (.cons p1153 .nil))))) (by decide +kernel)
private theorem p3081360323 : Nat.Prime 3081360323 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (29069437, 1)]) (.cons p2 (.cons p53 (.cons p29069437 .nil))) (by decide +kernel)
private theorem row13876 : Covered 13876 13877 :=
  one (certified_pair (j:=13876) (d:=225) p3081359873 p3081360323 (by decide +kernel))
private theorem p40433 : Nat.Prime 40433 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (19, 2)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p3081803261 : Nat.Prime 3081803261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (37, 1), (103, 1), (40433, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p103 (.cons p40433 .nil))))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p19447 : Nat.Prime 19447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p21702853 : Nat.Prime 21702853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (19447, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p19447 .nil)))) (by decide +kernel)
private theorem p3081805127 : Nat.Prime 3081805127 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (21702853, 1)]) (.cons p2 (.cons p71 (.cons p21702853 .nil))) (by decide +kernel)
private theorem row13877 : Covered 13877 13878 :=
  one (certified_pair (j:=13877) (d:=933) p3081803261 p3081805127 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p229847 : Nat.Prime 229847 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (2803, 1)]) (.cons p2 (.cons p41 (.cons p2803 .nil))) (by decide +kernel)
private theorem p3082248271 : Nat.Prime 3082248271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (149, 1), (229847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p229847 .nil))))) (by decide +kernel)
private theorem p48091 : Nat.Prime 48091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p229 .nil))))) (by decide +kernel)
private theorem p3082248373 : Nat.Prime 3082248373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (109, 1), (48091, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p48091 .nil))))) (by decide +kernel)
private theorem row13878 : Covered 13878 13879 :=
  one (certified_pair (j:=13878) (d:=51) p3082248271 p3082248373 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p1177499 : Nat.Prime 1177499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (151, 1), (557, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p557 .nil)))) (by decide +kernel)
private theorem p3082692383 : Nat.Prime 3082692383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (1177499, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p1177499 .nil))))) (by decide +kernel)
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p54311 : Nat.Prime 54311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (5431, 1)]) (.cons p2 (.cons p5 (.cons p5431 .nil))) (by decide +kernel)
private theorem p14012239 : Nat.Prime 14012239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (43, 1), (54311, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p54311 .nil)))) (by decide +kernel)
private theorem p3082692581 : Nat.Prime 3082692581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (14012239, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p14012239 .nil)))) (by decide +kernel)
private theorem row13879 : Covered 13879 13880 :=
  one (certified_pair (j:=13879) (d:=99) p3082692383 p3082692581 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p3083136659 : Nat.Prime 3083136659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (937, 1), (2423, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p937 (.cons p2423 .nil))))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p10141897 : Nat.Prime 10141897 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (19, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p967 .nil))))) (by decide +kernel)
private theorem p3083136689 : Nat.Prime 3083136689 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (10141897, 1)]) (.cons p2 (.cons p19 (.cons p10141897 .nil))) (by decide +kernel)
private theorem row13880 : Covered 13880 13881 :=
  one (certified_pair (j:=13880) (d:=15) p3083136659 p3083136689 (by decide +kernel))
private theorem p1435559 : Nat.Prime 1435559 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (53, 1), (467, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p467 .nil)))) (by decide +kernel)
private theorem p3083580733 : Nat.Prime 3083580733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (179, 1), (1435559, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p1435559 .nil)))) (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3083581063 : Nat.Prime 3083581063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (409, 1), (5171, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p5171 .nil)))) (by decide +kernel)
private theorem row13881 : Covered 13881 13882 :=
  one (certified_pair (j:=13881) (d:=165) p3083580733 p3083581063 (by decide +kernel))
private theorem p13613 : Nat.Prime 13613 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (83, 1)]) (.cons p2 (.cons p41 (.cons p83 .nil))) (by decide +kernel)
private theorem p3084025151 : Nat.Prime 3084025151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (23, 1), (197, 1), (13613, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p197 (.cons p13613 .nil))))) (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p27767 : Nat.Prime 27767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13883, 1)]) (.cons p2 (.cons p13883 .nil)) (by decide +kernel)
private theorem p3084025157 : Nat.Prime 3084025157 :=
  certified_prime (a:=2) (f:=[(2, 2), (27767, 2)]) (.cons p2 (.cons p27767 .nil)) (by decide +kernel)
private theorem row13882 : Covered 13882 13883 :=
  one (certified_pair (j:=13882) (d:=3) p3084025151 p3084025157 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p137699 : Nat.Prime 137699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (569, 1)]) (.cons p2 (.cons p11 (.cons p569 .nil))) (by decide +kernel)
private theorem p275399 : Nat.Prime 275399 :=
  certified_prime (a:=11) (f:=[(2, 1), (137699, 1)]) (.cons p2 (.cons p137699 .nil)) (by decide +kernel)
private theorem p22031921 : Nat.Prime 22031921 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (275399, 1)]) (.cons p2 (.cons p5 (.cons p275399 .nil))) (by decide +kernel)
private theorem p3084468941 : Nat.Prime 3084468941 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (22031921, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22031921 .nil)))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p131939 : Nat.Prime 131939 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (1609, 1)]) (.cons p2 (.cons p41 (.cons p1609 .nil))) (by decide +kernel)
private theorem p3084469943 : Nat.Prime 3084469943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11689, 1), (131939, 1)]) (.cons p2 (.cons p11689 (.cons p131939 .nil))) (by decide +kernel)
private theorem row13883 : Covered 13883 13884 :=
  one (certified_pair (j:=13883) (d:=501) p3084468941 p3084469943 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p8033629 : Nat.Prime 8033629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (389, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p3084913537 : Nat.Prime 3084913537 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (8033629, 1)]) (.cons p2 (.cons p3 (.cons p8033629 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p351437 : Nat.Prime 351437 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (853, 1)]) (.cons p2 (.cons p103 (.cons p853 .nil))) (by decide +kernel)
private theorem p3084913987 : Nat.Prime 3084913987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (351437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p351437 .nil)))))) (by decide +kernel)
private theorem row13884 : Covered 13884 13885 :=
  one (certified_pair (j:=13884) (d:=225) p3084913537 p3084913987 (by decide +kernel))
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p3085357799 : Nat.Prime 3085357799 :=
  certified_prime (a:=19) (f:=[(2, 1), (79, 1), (1229, 1), (15889, 1)]) (.cons p2 (.cons p79 (.cons p1229 (.cons p15889 .nil)))) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p10007 : Nat.Prime 10007 :=
  certified_prime (a:=5) (f:=[(2, 1), (5003, 1)]) (.cons p2 (.cons p5003 .nil)) (by decide +kernel)
private theorem p16411481 : Nat.Prime 16411481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (10007, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p10007 .nil)))) (by decide +kernel)
private theorem p3085358429 : Nat.Prime 3085358429 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (16411481, 1)]) (.cons p2 (.cons p47 (.cons p16411481 .nil))) (by decide +kernel)
private theorem row13885 : Covered 13885 13886 :=
  one (certified_pair (j:=13885) (d:=315) p3085357799 p3085358429 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p3085802189 : Nat.Prime 3085802189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (41, 1), (59, 1), (1571, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p41 (.cons p59 (.cons p1571 .nil)))))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p3085802807 : Nat.Prime 3085802807 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (31, 1), (1171, 1), (2237, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p1171 (.cons p2237 .nil))))) (by decide +kernel)
private theorem row13886 : Covered 13886 13887 :=
  one (certified_pair (j:=13886) (d:=309) p3085802189 p3085802807 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3086246887 : Nat.Prime 3086246887 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (37, 1), (71, 1), (103, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 (.cons p103 (.cons p1901 .nil)))))) (by decide +kernel)
private theorem p1224701 : Nat.Prime 1224701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p331 .nil)))) (by decide +kernel)
private theorem p7348207 : Nat.Prime 7348207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1224701, 1)]) (.cons p2 (.cons p3 (.cons p1224701 .nil))) (by decide +kernel)
private theorem p3086246941 : Nat.Prime 3086246941 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (7348207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p7348207 .nil))))) (by decide +kernel)
private theorem row13887 : Covered 13887 13888 :=
  one (certified_pair (j:=13887) (d:=27) p3086246887 p3086246941 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p3086691203 : Nat.Prime 3086691203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1447, 1), (21767, 1)]) (.cons p2 (.cons p7 (.cons p1447 (.cons p21767 .nil)))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p3086691521 : Nat.Prime 3086691521 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (11, 1), (227, 1), (3863, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 (.cons p3863 .nil))))) (by decide +kernel)
private theorem row13888 : Covered 13888 13889 :=
  one (certified_pair (j:=13888) (d:=159) p3086691203 p3086691521 (by decide +kernel))
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p3087135773 : Nat.Prime 3087135773 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (241, 1), (5791, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p241 (.cons p5791 .nil))))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p22447 : Nat.Prime 22447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3087135911 : Nat.Prime 3087135911 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (17, 1), (809, 1), (22447, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p809 (.cons p22447 .nil))))) (by decide +kernel)
private theorem row13889 : Covered 13889 13890 :=
  one (certified_pair (j:=13889) (d:=69) p3087135773 p3087135911 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p40841 : Nat.Prime 40841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p5717741 : Nat.Prime 5717741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (40841, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p40841 .nil)))) (by decide +kernel)
private theorem p3087580141 : Nat.Prime 3087580141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (5717741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5717741 .nil)))) (by decide +kernel)
private theorem p9811 : Nat.Prime 9811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3087580567 : Nat.Prime 3087580567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (127, 1), (9811, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p127 (.cons p9811 .nil)))))) (by decide +kernel)
private theorem row13890 : Covered 13890 13891 :=
  one (certified_pair (j:=13890) (d:=213) p3087580141 p3087580567 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p200443 : Nat.Prime 200443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3037 .nil)))) (by decide +kernel)
private theorem p3088024859 : Nat.Prime 3088024859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7703, 1), (200443, 1)]) (.cons p2 (.cons p7703 (.cons p200443 .nil))) (by decide +kernel)
private theorem p25849 : Nat.Prime 25849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p3088024937 : Nat.Prime 3088024937 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (137, 1), (25849, 1)]) (.cons p2 (.cons p109 (.cons p137 (.cons p25849 .nil)))) (by decide +kernel)
private theorem row13891 : Covered 13891 13892 :=
  one (certified_pair (j:=13891) (d:=39) p3088024859 p3088024937 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10631 : Nat.Prime 10631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p85049 : Nat.Prime 85049 :=
  certified_prime (a:=3) (f:=[(2, 3), (10631, 1)]) (.cons p2 (.cons p10631 .nil)) (by decide +kernel)
private theorem p3088469387 : Nat.Prime 3088469387 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (271, 1), (85049, 1)]) (.cons p2 (.cons p67 (.cons p271 (.cons p85049 .nil)))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3088469561 : Nat.Prime 3088469561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (17, 1), (283, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p283 (.cons p1459 .nil)))))) (by decide +kernel)
private theorem row13892 : Covered 13892 13893 :=
  one (certified_pair (j:=13892) (d:=87) p3088469387 p3088469561 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p3088913851 : Nat.Prime 3088913851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (227, 1), (2749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p227 (.cons p2749 .nil)))))) (by decide +kernel)
private theorem p11700433 : Nat.Prime 11700433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (193, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p421 .nil)))) (by decide +kernel)
private theorem p3088914313 : Nat.Prime 3088914313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (11700433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11700433 .nil)))) (by decide +kernel)
private theorem row13893 : Covered 13893 13894 :=
  one (certified_pair (j:=13893) (d:=231) p3088913851 p3088914313 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p426707 : Nat.Prime 426707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p1544679341 : Nat.Prime 1544679341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (181, 1), (426707, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p426707 .nil)))) (by decide +kernel)
private theorem p3089358683 : Nat.Prime 3089358683 :=
  certified_prime (a:=2) (f:=[(2, 1), (1544679341, 1)]) (.cons p2 (.cons p1544679341 .nil)) (by decide +kernel)
private theorem p77233969 : Nat.Prime 77233969 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (193, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p397 .nil))))) (by decide +kernel)
private theorem p3089358761 : Nat.Prime 3089358761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (77233969, 1)]) (.cons p2 (.cons p5 (.cons p77233969 .nil))) (by decide +kernel)
private theorem row13894 : Covered 13894 13895 :=
  one (certified_pair (j:=13894) (d:=39) p3089358683 p3089358761 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p3089802761 : Nat.Prime 3089802761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 2), (467, 1), (1367, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p467 (.cons p1367 .nil))))) (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3089804027 : Nat.Prime 3089804027 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (67, 1), (229, 1), (5923, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p229 (.cons p5923 .nil))))) (by decide +kernel)
private theorem row13895 : Covered 13895 13896 :=
  one (certified_pair (j:=13895) (d:=633) p3089802761 p3089804027 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p3090247117 : Nat.Prime 3090247117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (43, 1), (461, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p461 (.cons p1181 .nil)))))) (by decide +kernel)
private theorem p22709 : Nat.Prime 22709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (811, 1)]) (.cons p2 (.cons p7 (.cons p811 .nil))) (by decide +kernel)
private theorem p408763 : Nat.Prime 408763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (22709, 1)]) (.cons p2 (.cons p3 (.cons p22709 .nil))) (by decide +kernel)
private theorem p4087631 : Nat.Prime 4087631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (408763, 1)]) (.cons p2 (.cons p5 (.cons p408763 .nil))) (by decide +kernel)
private theorem p73577359 : Nat.Prime 73577359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (4087631, 1)]) (.cons p2 (.cons p3 (.cons p4087631 .nil))) (by decide +kernel)
private theorem p3090249079 : Nat.Prime 3090249079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (73577359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73577359 .nil)))) (by decide +kernel)
private theorem row13896 : Covered 13896 13897 :=
  one (certified_pair (j:=13896) (d:=981) p3090247117 p3090249079 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p11887279 : Nat.Prime 11887279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (257, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 (.cons p593 .nil))))) (by decide +kernel)
private theorem p118872791 : Nat.Prime 118872791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11887279, 1)]) (.cons p2 (.cons p5 (.cons p11887279 .nil))) (by decide +kernel)
private theorem p3090692567 : Nat.Prime 3090692567 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (118872791, 1)]) (.cons p2 (.cons p13 (.cons p118872791 .nil))) (by decide +kernel)
private theorem p46061 : Nat.Prime 46061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3090693101 : Nat.Prime 3090693101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (61, 1), (46061, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 (.cons p46061 .nil))))) (by decide +kernel)
private theorem row13897 : Covered 13897 13898 :=
  one (certified_pair (j:=13897) (d:=267) p3090692567 p3090693101 (by decide +kernel))
private theorem p454579 : Nat.Prime 454579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (239, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p317 .nil)))) (by decide +kernel)
private theorem p154556861 : Nat.Prime 154556861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (454579, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p454579 .nil)))) (by decide +kernel)
private theorem p3091137221 : Nat.Prime 3091137221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (154556861, 1)]) (.cons p2 (.cons p5 (.cons p154556861 .nil))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p34847 : Nat.Prime 34847 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3091137983 : Nat.Prime 3091137983 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (2609, 1), (34847, 1)]) (.cons p2 (.cons p17 (.cons p2609 (.cons p34847 .nil)))) (by decide +kernel)
private theorem row13898 : Covered 13898 13899 :=
  one (certified_pair (j:=13898) (d:=381) p3091137221 p3091137983 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p15359 : Nat.Prime 15359 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p1097 .nil))) (by decide +kernel)
private theorem p3091582393 : Nat.Prime 3091582393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (8387, 1), (15359, 1)]) (.cons p2 (.cons p3 (.cons p8387 (.cons p15359 .nil)))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3091582411 : Nat.Prime 3091582411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (199, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p199 (.cons p2551 .nil))))))) (by decide +kernel)
private theorem row13899 : Covered 13899 13900 :=
  one (certified_pair (j:=13899) (d:=9) p3091582393 p3091582411 (by decide +kernel))
private theorem p22273 : Nat.Prime 22273 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p23074829 : Nat.Prime 23074829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (22273, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p22273 .nil)))) (by decide +kernel)
private theorem p3092027087 : Nat.Prime 3092027087 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (23074829, 1)]) (.cons p2 (.cons p67 (.cons p23074829 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p914801 : Nat.Prime 914801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (2287, 1)]) (.cons p2 (.cons p5 (.cons p2287 .nil))) (by decide +kernel)
private theorem p3092027381 : Nat.Prime 3092027381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (914801, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p914801 .nil)))) (by decide +kernel)
private theorem row13900 : Covered 13900 13901 :=
  one (certified_pair (j:=13900) (d:=147) p3092027087 p3092027381 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p10529 : Nat.Prime 10529 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p21059 : Nat.Prime 21059 :=
  certified_prime (a:=2) (f:=[(2, 1), (10529, 1)]) (.cons p2 (.cons p10529 .nil)) (by decide +kernel)
private theorem p118941233 : Nat.Prime 118941233 :=
  certified_prime (a:=3) (f:=[(2, 4), (353, 1), (21059, 1)]) (.cons p2 (.cons p353 (.cons p21059 .nil))) (by decide +kernel)
private theorem p3092472059 : Nat.Prime 3092472059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (118941233, 1)]) (.cons p2 (.cons p13 (.cons p118941233 .nil))) (by decide +kernel)
private theorem p3092472137 : Nat.Prime 3092472137 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (37, 1), (73, 1), (101, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p73 (.cons p101 (.cons p109 .nil)))))) (by decide +kernel)
private theorem row13901 : Covered 13901 13902 :=
  one (certified_pair (j:=13901) (d:=39) p3092472059 p3092472137 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p3092916847 : Nat.Prime 3092916847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (1877, 1), (4099, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1877 (.cons p4099 .nil))))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p94933 : Nat.Prime 94933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p3092917141 : Nat.Prime 3092917141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (181, 1), (94933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p94933 .nil))))) (by decide +kernel)
private theorem row13902 : Covered 13902 13903 :=
  one (certified_pair (j:=13902) (d:=147) p3092916847 p3092917141 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4701157 : Nat.Prime 4701157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (347, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p3093361307 : Nat.Prime 3093361307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (4701157, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p4701157 .nil)))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35151847 : Nat.Prime 35151847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (59, 1), (109, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p109 (.cons p911 .nil))))) (by decide +kernel)
private theorem p3093362537 : Nat.Prime 3093362537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (35151847, 1)]) (.cons p2 (.cons p11 (.cons p35151847 .nil))) (by decide +kernel)
private theorem row13903 : Covered 13903 13904 :=
  one (certified_pair (j:=13903) (d:=615) p3093361307 p3093362537 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1280549 : Nat.Prime 1280549 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (31, 1), (449, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p449 .nil)))) (by decide +kernel)
private theorem p10244393 : Nat.Prime 10244393 :=
  certified_prime (a:=3) (f:=[(2, 3), (1280549, 1)]) (.cons p2 (.cons p1280549 .nil)) (by decide +kernel)
private theorem p3093806687 : Nat.Prime 3093806687 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (10244393, 1)]) (.cons p2 (.cons p151 (.cons p10244393 .nil))) (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p773451769 : Nat.Prime 773451769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (59, 1), (83, 1), (6581, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p83 (.cons p6581 .nil))))) (by decide +kernel)
private theorem p3093807077 : Nat.Prime 3093807077 :=
  certified_prime (a:=2) (f:=[(2, 2), (773451769, 1)]) (.cons p2 (.cons p773451769 .nil)) (by decide +kernel)
private theorem row13904 : Covered 13904 13905 :=
  one (certified_pair (j:=13904) (d:=195) p3093806687 p3093807077 (by decide +kernel))
private theorem p9281 : Nat.Prime 9281 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p909539 : Nat.Prime 909539 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (9281, 1)]) (.cons p2 (.cons p7 (.cons p9281 .nil))) (by decide +kernel)
private theorem p3094251679 : Nat.Prime 3094251679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (7, 1), (909539, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p909539 .nil)))) (by decide +kernel)
private theorem p13571281 : Nat.Prime 13571281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (61, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p103 .nil))))) (by decide +kernel)
private theorem p3094252069 : Nat.Prime 3094252069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (13571281, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p13571281 .nil)))) (by decide +kernel)
private theorem row13905 : Covered 13905 13906 :=
  one (certified_pair (j:=13905) (d:=195) p3094251679 p3094252069 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p3094696793 : Nat.Prime 3094696793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (59, 1), (719, 1), (829, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p719 (.cons p829 .nil))))) (by decide +kernel)
private theorem p182041 : Nat.Prime 182041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1547348501 : Nat.Prime 1547348501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 3), (17, 1), (182041, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p182041 .nil)))) (by decide +kernel)
private theorem p3094697003 : Nat.Prime 3094697003 :=
  certified_prime (a:=2) (f:=[(2, 1), (1547348501, 1)]) (.cons p2 (.cons p1547348501 .nil)) (by decide +kernel)
private theorem row13906 : Covered 13906 13907 :=
  one (certified_pair (j:=13906) (d:=105) p3094696793 p3094697003 (by decide +kernel))
private theorem p789577 : Nat.Prime 789577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (167, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p197 .nil)))) (by decide +kernel)
private theorem p31583081 : Nat.Prime 31583081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (789577, 1)]) (.cons p2 (.cons p5 (.cons p789577 .nil))) (by decide +kernel)
private theorem p3095141939 : Nat.Prime 3095141939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (31583081, 1)]) (.cons p2 (.cons p7 (.cons p31583081 .nil))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p193446373 : Nat.Prime 193446373 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (61, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p61 (.cons p1987 .nil)))))) (by decide +kernel)
private theorem p3095141969 : Nat.Prime 3095141969 :=
  certified_prime (a:=3) (f:=[(2, 4), (193446373, 1)]) (.cons p2 (.cons p193446373 .nil)) (by decide +kernel)
private theorem row13907 : Covered 13907 13908 :=
  one (certified_pair (j:=13907) (d:=15) p3095141939 p3095141969 (by decide +kernel))
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3095587003 : Nat.Prime 3095587003 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (41, 1), (1097, 1), (11471, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1097 (.cons p11471 .nil))))) (by decide +kernel)
private theorem p43649 : Nat.Prime 43649 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p3095587081 : Nat.Prime 3095587081 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (197, 1), (43649, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p43649 .nil))))) (by decide +kernel)
private theorem row13908 : Covered 13908 13909 :=
  one (certified_pair (j:=13908) (d:=39) p3095587003 p3095587081 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p32936509 : Nat.Prime 32936509 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (31, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p2683 .nil))))) (by decide +kernel)
private theorem p3096031847 : Nat.Prime 3096031847 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (32936509, 1)]) (.cons p2 (.cons p47 (.cons p32936509 .nil))) (by decide +kernel)
private theorem p22349 : Nat.Prime 22349 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (151, 1)]) (.cons p2 (.cons p37 (.cons p151 .nil))) (by decide +kernel)
private theorem p44699 : Nat.Prime 44699 :=
  certified_prime (a:=2) (f:=[(2, 1), (22349, 1)]) (.cons p2 (.cons p22349 .nil)) (by decide +kernel)
private theorem p3307727 : Nat.Prime 3307727 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (44699, 1)]) (.cons p2 (.cons p37 (.cons p44699 .nil))) (by decide +kernel)
private theorem p774008119 : Nat.Prime 774008119 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (13, 1), (3307727, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3307727 .nil)))) (by decide +kernel)
private theorem p3096032477 : Nat.Prime 3096032477 :=
  certified_prime (a:=2) (f:=[(2, 2), (774008119, 1)]) (.cons p2 (.cons p774008119 .nil)) (by decide +kernel)
private theorem row13909 : Covered 13909 13910 :=
  one (certified_pair (j:=13909) (d:=315) p3096031847 p3096032477 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p356737 : Nat.Prime 356737 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p3096477161 : Nat.Prime 3096477161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (31, 1), (356737, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p356737 .nil))))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p541153 : Nat.Prime 541153 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (1879, 1)]) (.cons p2 (.cons p3 (.cons p1879 .nil))) (by decide +kernel)
private theorem p3096477467 : Nat.Prime 3096477467 :=
  certified_prime (a:=2) (f:=[(2, 1), (2861, 1), (541153, 1)]) (.cons p2 (.cons p2861 (.cons p541153 .nil))) (by decide +kernel)
private theorem row13910 : Covered 13910 13911 :=
  one (certified_pair (j:=13910) (d:=153) p3096477161 p3096477467 (by decide +kernel))
private theorem p16943 : Nat.Prime 16943 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (197, 1)]) (.cons p2 (.cons p43 (.cons p197 .nil))) (by decide +kernel)
private theorem p237203 : Nat.Prime 237203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (16943, 1)]) (.cons p2 (.cons p7 (.cons p16943 .nil))) (by decide +kernel)
private theorem p3096922369 : Nat.Prime 3096922369 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1), (17, 1), (237203, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p237203 .nil)))) (by decide +kernel)
private theorem p69431 : Nat.Prime 69431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (53, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p131 .nil)))) (by decide +kernel)
private theorem p138863 : Nat.Prime 138863 :=
  certified_prime (a:=5) (f:=[(2, 1), (69431, 1)]) (.cons p2 (.cons p69431 .nil)) (by decide +kernel)
private theorem p3096922627 : Nat.Prime 3096922627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (59, 1), (138863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p138863 .nil))))) (by decide +kernel)
private theorem row13911 : Covered 13911 13912 :=
  one (certified_pair (j:=13911) (d:=129) p3096922369 p3096922627 (by decide +kernel))
private theorem p13907 : Nat.Prime 13907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p17 (.cons p409 .nil))) (by decide +kernel)
private theorem p5340289 : Nat.Prime 5340289 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 1), (13907, 1)]) (.cons p2 (.cons p3 (.cons p13907 .nil))) (by decide +kernel)
private theorem p3097367621 : Nat.Prime 3097367621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (5340289, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p5340289 .nil)))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p28817 : Nat.Prime 28817 :=
  certified_prime (a:=3) (f:=[(2, 4), (1801, 1)]) (.cons p2 (.cons p1801 .nil)) (by decide +kernel)
private theorem p2247727 : Nat.Prime 2247727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (28817, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p28817 .nil)))) (by decide +kernel)
private theorem p3097367807 : Nat.Prime 3097367807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (53, 1), (2247727, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p2247727 .nil)))) (by decide +kernel)
private theorem row13912 : Covered 13912 13913 :=
  one (certified_pair (j:=13912) (d:=93) p3097367621 p3097367807 (by decide +kernel))
private theorem p27361 : Nat.Prime 27361 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p8372467 : Nat.Prime 8372467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (27361, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p27361 .nil)))) (by decide +kernel)
private theorem p3097812791 : Nat.Prime 3097812791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (37, 1), (8372467, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p8372467 .nil)))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p21512591 : Nat.Prime 21512591 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (11, 2), (23, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p773 .nil))))) (by decide +kernel)
private theorem p129075547 : Nat.Prime 129075547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (21512591, 1)]) (.cons p2 (.cons p3 (.cons p21512591 .nil))) (by decide +kernel)
private theorem p774453283 : Nat.Prime 774453283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (129075547, 1)]) (.cons p2 (.cons p3 (.cons p129075547 .nil))) (by decide +kernel)
private theorem p3097813133 : Nat.Prime 3097813133 :=
  certified_prime (a:=2) (f:=[(2, 2), (774453283, 1)]) (.cons p2 (.cons p774453283 .nil)) (by decide +kernel)
private theorem row13913 : Covered 13913 13914 :=
  one (certified_pair (j:=13913) (d:=171) p3097812791 p3097813133 (by decide +kernel))
private theorem p21821 : Nat.Prime 21821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1091, 1)]) (.cons p2 (.cons p5 (.cons p1091 .nil))) (by decide +kernel)
private theorem p130927 : Nat.Prime 130927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (21821, 1)]) (.cons p2 (.cons p3 (.cons p21821 .nil))) (by decide +kernel)
private theorem p7593767 : Nat.Prime 7593767 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (130927, 1)]) (.cons p2 (.cons p29 (.cons p130927 .nil))) (by decide +kernel)
private theorem p3098256937 : Nat.Prime 3098256937 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (7593767, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7593767 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p3098259547 : Nat.Prime 3098259547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (2203, 1), (5717, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2203 (.cons p5717 .nil))))) (by decide +kernel)
private theorem row13914 : Covered 13914 13915 :=
  one (certified_pair (j:=13914) (d:=1305) p3098256937 p3098259547 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p10867 : Nat.Prime 10867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p1811 .nil))) (by decide +kernel)
private theorem p71287 : Nat.Prime 71287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 2)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p3098703317 : Nat.Prime 3098703317 :=
  certified_prime (a:=2) (f:=[(2, 2), (10867, 1), (71287, 1)]) (.cons p2 (.cons p10867 (.cons p71287 .nil))) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p3098703791 : Nat.Prime 3098703791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (743, 1), (4583, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p743 (.cons p4583 .nil)))))) (by decide +kernel)
private theorem row13915 : Covered 13915 13916 :=
  one (certified_pair (j:=13915) (d:=237) p3098703317 p3098703791 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p11148017 : Nat.Prime 11148017 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (97, 1), (653, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p653 .nil)))) (by decide +kernel)
private theorem p3099148727 : Nat.Prime 3099148727 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (11148017, 1)]) (.cons p2 (.cons p139 (.cons p11148017 .nil))) (by decide +kernel)
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p127579 : Nat.Prime 127579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1933 .nil)))) (by decide +kernel)
private theorem p3099149069 : Nat.Prime 3099149069 :=
  certified_prime (a:=2) (f:=[(2, 2), (6073, 1), (127579, 1)]) (.cons p2 (.cons p6073 (.cons p127579 .nil))) (by decide +kernel)
private theorem row13916 : Covered 13916 13917 :=
  one (certified_pair (j:=13916) (d:=171) p3099148727 p3099149069 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p129149759 : Nat.Prime 129149759 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (373, 1), (4679, 1)]) (.cons p2 (.cons p37 (.cons p373 (.cons p4679 .nil)))) (by decide +kernel)
private theorem p3099594217 : Nat.Prime 3099594217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (129149759, 1)]) (.cons p2 (.cons p3 (.cons p129149759 .nil))) (by decide +kernel)
private theorem p19759 : Nat.Prime 19759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3099594331 : Nat.Prime 3099594331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (83, 1), (19759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p19759 .nil)))))) (by decide +kernel)
private theorem row13917 : Covered 13917 13918 :=
  one (certified_pair (j:=13917) (d:=57) p3099594217 p3099594331 (by decide +kernel))
private theorem p33696083 : Nat.Prime 33696083 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (131, 1), (967, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p131 (.cons p967 .nil))))) (by decide +kernel)
private theorem p3100039637 : Nat.Prime 3100039637 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (33696083, 1)]) (.cons p2 (.cons p23 (.cons p33696083 .nil))) (by decide +kernel)
private theorem p67489 : Nat.Prime 67489 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3100039727 : Nat.Prime 3100039727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (193, 1), (67489, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p193 (.cons p67489 .nil))))) (by decide +kernel)
private theorem row13918 : Covered 13918 13919 :=
  one (certified_pair (j:=13918) (d:=45) p3100039637 p3100039727 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p12111269 : Nat.Prime 12111269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (283, 1), (823, 1)]) (.cons p2 (.cons p13 (.cons p283 (.cons p823 .nil)))) (by decide +kernel)
private theorem p387560609 : Nat.Prime 387560609 :=
  certified_prime (a:=3) (f:=[(2, 5), (12111269, 1)]) (.cons p2 (.cons p12111269 .nil)) (by decide +kernel)
private theorem p3100484873 : Nat.Prime 3100484873 :=
  certified_prime (a:=3) (f:=[(2, 3), (387560609, 1)]) (.cons p2 (.cons p387560609 .nil)) (by decide +kernel)
private theorem p62801 : Nat.Prime 62801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p3100485371 : Nat.Prime 3100485371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4937, 1), (62801, 1)]) (.cons p2 (.cons p5 (.cons p4937 (.cons p62801 .nil)))) (by decide +kernel)
private theorem row13919 : Covered 13919 13920 :=
  one (certified_pair (j:=13919) (d:=249) p3100484873 p3100485371 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p516821681 : Nat.Prime 516821681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1103, 1), (5857, 1)]) (.cons p2 (.cons p5 (.cons p1103 (.cons p5857 .nil)))) (by decide +kernel)
private theorem p3100930087 : Nat.Prime 3100930087 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (516821681, 1)]) (.cons p2 (.cons p3 (.cons p516821681 .nil))) (by decide +kernel)
private theorem p20149 : Nat.Prime 20149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3100931101 : Nat.Prime 3100931101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2), (19, 1), (20149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p20149 .nil))))) (by decide +kernel)
private theorem row13920 : Covered 13920 13921 :=
  one (certified_pair (j:=13920) (d:=507) p3100930087 p3100931101 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3101375153 : Nat.Prime 3101375153 :=
  certified_prime (a:=3) (f:=[(2, 4), (173, 1), (359, 1), (3121, 1)]) (.cons p2 (.cons p173 (.cons p359 (.cons p3121 .nil)))) (by decide +kernel)
private theorem p4468843 : Nat.Prime 4468843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (29, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p3101377043 : Nat.Prime 3101377043 :=
  certified_prime (a:=2) (f:=[(2, 1), (347, 1), (4468843, 1)]) (.cons p2 (.cons p347 (.cons p4468843 .nil))) (by decide +kernel)
private theorem row13921 : Covered 13921 13922 :=
  one (certified_pair (j:=13921) (d:=945) p3101375153 p3101377043 (by decide +kernel))
private theorem p3101821397 : Nat.Prime 3101821397 :=
  certified_prime (a:=3) (f:=[(2, 2), (53, 2), (59, 1), (4679, 1)]) (.cons p2 (.cons p53 (.cons p59 (.cons p4679 .nil)))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p3101821871 : Nat.Prime 3101821871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (31, 1), (47, 1), (1789, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p31 (.cons p47 (.cons p1789 .nil))))))) (by decide +kernel)
private theorem row13922 : Covered 13922 13923 :=
  one (certified_pair (j:=13922) (d:=237) p3101821397 p3101821871 (by decide +kernel))
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p265151 : Nat.Prime 265151 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (5303, 1)]) (.cons p2 (.cons p5 (.cons p5303 .nil))) (by decide +kernel)
private theorem p3102266701 : Nat.Prime 3102266701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1), (265151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p265151 .nil))))) (by decide +kernel)
private theorem p534137 : Nat.Prime 534137 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1), (373, 1)]) (.cons p2 (.cons p179 (.cons p373 .nil))) (by decide +kernel)
private theorem p517044617 : Nat.Prime 517044617 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (534137, 1)]) (.cons p2 (.cons p11 (.cons p534137 .nil))) (by decide +kernel)
private theorem p3102267703 : Nat.Prime 3102267703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (517044617, 1)]) (.cons p2 (.cons p3 (.cons p517044617 .nil))) (by decide +kernel)
private theorem row13923 : Covered 13923 13924 :=
  one (certified_pair (j:=13923) (d:=501) p3102266701 p3102267703 (by decide +kernel))
private theorem p387839 : Nat.Prime 387839 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (17, 2), (61, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7756781 : Nat.Prime 7756781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (387839, 1)]) (.cons p2 (.cons p5 (.cons p387839 .nil))) (by decide +kernel)
private theorem p62054249 : Nat.Prime 62054249 :=
  certified_prime (a:=3) (f:=[(2, 3), (7756781, 1)]) (.cons p2 (.cons p7756781 .nil)) (by decide +kernel)
private theorem p3102712451 : Nat.Prime 3102712451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (62054249, 1)]) (.cons p2 (.cons p5 (.cons p62054249 .nil))) (by decide +kernel)
private theorem p11243 : Nat.Prime 11243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p629609 : Nat.Prime 629609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11243, 1)]) (.cons p2 (.cons p7 (.cons p11243 .nil))) (by decide +kernel)
private theorem p3102713153 : Nat.Prime 3102713153 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (629609, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p629609 .nil)))) (by decide +kernel)
private theorem row13924 : Covered 13924 13925 :=
  one (certified_pair (j:=13924) (d:=351) p3102712451 p3102713153 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1551579143 : Nat.Prime 1551579143 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (941, 1), (3697, 1)]) (.cons p2 (.cons p223 (.cons p941 (.cons p3697 .nil)))) (by decide +kernel)
private theorem p3103158287 : Nat.Prime 3103158287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1551579143, 1)]) (.cons p2 (.cons p1551579143 .nil)) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p24469 : Nat.Prime 24469 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p2039 .nil))) (by decide +kernel)
private theorem p3103158581 : Nat.Prime 3103158581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (373, 1), (24469, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p373 (.cons p24469 .nil))))) (by decide +kernel)
private theorem row13925 : Covered 13925 13926 :=
  one (certified_pair (j:=13925) (d:=147) p3103158287 p3103158581 (by decide +kernel))
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p35573 : Nat.Prime 35573 :=
  certified_prime (a:=2) (f:=[(2, 2), (8893, 1)]) (.cons p2 (.cons p8893 .nil)) (by decide +kernel)
private theorem p3103601959 : Nat.Prime 3103601959 :=
  certified_prime (a:=33) (f:=[(2, 1), (3, 2), (37, 1), (131, 1), (35573, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p131 (.cons p35573 .nil))))) (by decide +kernel)
private theorem p11161 : Nat.Prime 11161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p23173 : Nat.Prime 23173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p3103606237 : Nat.Prime 3103606237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11161, 1), (23173, 1)]) (.cons p2 (.cons p3 (.cons p11161 (.cons p23173 .nil)))) (by decide +kernel)
private theorem row13926 : Covered 13926 13927 :=
  one (certified_pair (j:=13926) (d:=2139) p3103601959 p3103606237 (by decide +kernel))
private theorem p4252123 : Nat.Prime 4252123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 2), (1607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1607 .nil)))) (by decide +kernel)
private theorem p3104049791 : Nat.Prime 3104049791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (73, 1), (4252123, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p4252123 .nil)))) (by decide +kernel)
private theorem p3104049797 : Nat.Prime 3104049797 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 2), (313, 2)]) (.cons p2 (.cons p89 (.cons p313 .nil))) (by decide +kernel)
private theorem row13927 : Covered 13927 13928 :=
  one (certified_pair (j:=13927) (d:=3) p3104049791 p3104049797 (by decide +kernel))
private theorem p3104494637 : Nat.Prime 3104494637 :=
  certified_prime (a:=2) (f:=[(2, 2), (463, 1), (937, 1), (1789, 1)]) (.cons p2 (.cons p463 (.cons p937 (.cons p1789 .nil)))) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8963 : Nat.Prime 8963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4481, 1)]) (.cons p2 (.cons p4481 .nil)) (by decide +kernel)
private theorem p141113473 : Nat.Prime 141113473 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (41, 1), (8963, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p8963 .nil)))) (by decide +kernel)
private theorem p3104496407 : Nat.Prime 3104496407 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (141113473, 1)]) (.cons p2 (.cons p11 (.cons p141113473 .nil))) (by decide +kernel)
private theorem row13928 : Covered 13928 13929 :=
  one (certified_pair (j:=13928) (d:=885) p3104494637 p3104496407 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3104941141 : Nat.Prime 3104941141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (619, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p619 (.cons p1327 .nil)))))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p343391 : Nat.Prime 343391 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (23, 1), (1493, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p3104941423 : Nat.Prime 3104941423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1), (343391, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 (.cons p343391 .nil))))) (by decide +kernel)
private theorem row13929 : Covered 13929 13930 :=
  one (certified_pair (j:=13929) (d:=141) p3104941141 p3104941423 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3105386981 : Nat.Prime 3105386981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 2), (383, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p383 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p73037 : Nat.Prime 73037 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 2)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p3105387167 : Nat.Prime 3105387167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3037, 1), (73037, 1)]) (.cons p2 (.cons p7 (.cons p3037 (.cons p73037 .nil)))) (by decide +kernel)
private theorem row13930 : Covered 13930 13931 :=
  one (certified_pair (j:=13930) (d:=93) p3105386981 p3105387167 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p15859 : Nat.Prime 15859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p539207 : Nat.Prime 539207 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (15859, 1)]) (.cons p2 (.cons p17 (.cons p15859 .nil))) (by decide +kernel)
private theorem p129409681 : Nat.Prime 129409681 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (539207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p539207 .nil)))) (by decide +kernel)
private theorem p776458087 : Nat.Prime 776458087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (129409681, 1)]) (.cons p2 (.cons p3 (.cons p129409681 .nil))) (by decide +kernel)
private theorem p3105832349 : Nat.Prime 3105832349 :=
  certified_prime (a:=2) (f:=[(2, 2), (776458087, 1)]) (.cons p2 (.cons p776458087 .nil)) (by decide +kernel)
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p1552916723 : Nat.Prime 1552916723 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 3), (197, 1), (11491, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p11491 .nil)))) (by decide +kernel)
private theorem p3105833447 : Nat.Prime 3105833447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1552916723, 1)]) (.cons p2 (.cons p1552916723 .nil)) (by decide +kernel)
private theorem row13931 : Covered 13931 13932 :=
  one (certified_pair (j:=13931) (d:=549) p3105832349 p3105833447 (by decide +kernel))
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1602827 : Nat.Prime 1602827 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (15121, 1)]) (.cons p2 (.cons p53 (.cons p15121 .nil))) (by decide +kernel)
private theorem p3106278727 : Nat.Prime 3106278727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (1602827, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p1602827 .nil))))) (by decide +kernel)
private theorem p4706483 : Nat.Prime 4706483 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (67, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p67 (.cons p103 .nil))))) (by decide +kernel)
private theorem p3106278781 : Nat.Prime 3106278781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (4706483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4706483 .nil))))) (by decide +kernel)
private theorem row13932 : Covered 13932 13933 :=
  one (certified_pair (j:=13932) (d:=27) p3106278727 p3106278781 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1026677 : Nat.Prime 1026677 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (37, 1), (991, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p991 .nil)))) (by decide +kernel)
private theorem p3106724603 : Nat.Prime 3106724603 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (89, 1), (1026677, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p1026677 .nil)))) (by decide +kernel)
private theorem p6967 : Nat.Prime 6967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p77668117 : Nat.Prime 77668117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (929, 1), (6967, 1)]) (.cons p2 (.cons p3 (.cons p929 (.cons p6967 .nil)))) (by decide +kernel)
private theorem p3106724681 : Nat.Prime 3106724681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (77668117, 1)]) (.cons p2 (.cons p5 (.cons p77668117 .nil))) (by decide +kernel)
private theorem row13933 : Covered 13933 13934 :=
  one (certified_pair (j:=13933) (d:=39) p3106724603 p3106724681 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p87187 : Nat.Prime 87187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p3107170307 : Nat.Prime 3107170307 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (173, 1), (87187, 1)]) (.cons p2 (.cons p103 (.cons p173 (.cons p87187 .nil)))) (by decide +kernel)
private theorem p6068693 : Nat.Prime 6068693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (193, 1), (1123, 1)]) (.cons p2 (.cons p7 (.cons p193 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p3107170817 : Nat.Prime 3107170817 :=
  certified_prime (a:=3) (f:=[(2, 9), (6068693, 1)]) (.cons p2 (.cons p6068693 .nil)) (by decide +kernel)
private theorem row13934 : Covered 13934 13935 :=
  one (certified_pair (j:=13934) (d:=255) p3107170307 p3107170817 (by decide +kernel))
private theorem p243391 : Nat.Prime 243391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p3107616289 : Nat.Prime 3107616289 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (7, 1), (19, 1), (243391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p243391 .nil))))) (by decide +kernel)
private theorem p5819507 : Nat.Prime 5819507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (23, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p31 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p3107616739 : Nat.Prime 3107616739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (5819507, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p5819507 .nil)))) (by decide +kernel)
private theorem row13935 : Covered 13935 13936 :=
  one (certified_pair (j:=13935) (d:=225) p3107616289 p3107616739 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p99109 : Nat.Prime 99109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p991091 : Nat.Prime 991091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (99109, 1)]) (.cons p2 (.cons p5 (.cons p99109 .nil))) (by decide +kernel)
private theorem p1554030689 : Nat.Prime 1554030689 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 2), (991091, 1)]) (.cons p2 (.cons p7 (.cons p991091 .nil))) (by decide +kernel)
private theorem p3108061379 : Nat.Prime 3108061379 :=
  certified_prime (a:=2) (f:=[(2, 1), (1554030689, 1)]) (.cons p2 (.cons p1554030689 .nil)) (by decide +kernel)
private theorem p3468821 : Nat.Prime 3468821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (251, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p691 .nil)))) (by decide +kernel)
private theorem p3108063617 : Nat.Prime 3108063617 :=
  certified_prime (a:=5) (f:=[(2, 7), (7, 1), (3468821, 1)]) (.cons p2 (.cons p7 (.cons p3468821 .nil))) (by decide +kernel)
private theorem row13936 : Covered 13936 13937 :=
  one (certified_pair (j:=13936) (d:=1119) p3108061379 p3108063617 (by decide +kernel))
private theorem p19913 : Nat.Prime 19913 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (131, 1)]) (.cons p2 (.cons p19 (.cons p131 .nil))) (by decide +kernel)
private theorem p517739 : Nat.Prime 517739 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19913, 1)]) (.cons p2 (.cons p13 (.cons p19913 .nil))) (by decide +kernel)
private theorem p1035479 : Nat.Prime 1035479 :=
  certified_prime (a:=7) (f:=[(2, 1), (517739, 1)]) (.cons p2 (.cons p517739 .nil)) (by decide +kernel)
private theorem p3108507959 : Nat.Prime 3108507959 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (79, 1), (1035479, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p1035479 .nil)))) (by decide +kernel)
private theorem p3108509069 : Nat.Prime 3108509069 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (73, 1), (1051, 1), (1447, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p1051 (.cons p1447 .nil))))) (by decide +kernel)
private theorem row13937 : Covered 13937 13938 :=
  one (certified_pair (j:=13937) (d:=555) p3108507959 p3108509069 (by decide +kernel))
private theorem p24337 : Nat.Prime 24337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3108954403 : Nat.Prime 3108954403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (151, 1), (24337, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p151 (.cons p24337 .nil))))) (by decide +kernel)
private theorem p3108954721 : Nat.Prime 3108954721 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (2539, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2539 (.cons p2551 .nil))))) (by decide +kernel)
private theorem row13938 : Covered 13938 13939 :=
  one (certified_pair (j:=13938) (d:=159) p3108954403 p3108954721 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p3109399721 : Nat.Prime 3109399721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (29, 1), (167, 1), (2293, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p167 (.cons p2293 .nil)))))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p33071 : Nat.Prime 33071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3307, 1)]) (.cons p2 (.cons p5 (.cons p3307 .nil))) (by decide +kernel)
private theorem p3109401563 : Nat.Prime 3109401563 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (887, 1), (33071, 1)]) (.cons p2 (.cons p53 (.cons p887 (.cons p33071 .nil)))) (by decide +kernel)
private theorem row13939 : Covered 13939 13940 :=
  one (certified_pair (j:=13939) (d:=921) p3109399721 p3109401563 (by decide +kernel))
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3109846367 : Nat.Prime 3109846367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (89, 1), (311, 1), (5107, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p311 (.cons p5107 .nil))))) (by decide +kernel)
private theorem p827087 : Nat.Prime 827087 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 2), (2447, 1)]) (.cons p2 (.cons p13 (.cons p2447 .nil))) (by decide +kernel)
private theorem p155492357 : Nat.Prime 155492357 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (827087, 1)]) (.cons p2 (.cons p47 (.cons p827087 .nil))) (by decide +kernel)
private theorem p3109847141 : Nat.Prime 3109847141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (155492357, 1)]) (.cons p2 (.cons p5 (.cons p155492357 .nil))) (by decide +kernel)
private theorem row13940 : Covered 13940 13941 :=
  one (certified_pair (j:=13940) (d:=387) p3109846367 p3109847141 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p29297 : Nat.Prime 29297 :=
  certified_prime (a:=3) (f:=[(2, 4), (1831, 1)]) (.cons p2 (.cons p1831 .nil)) (by decide +kernel)
private theorem p527347 : Nat.Prime 527347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29297, 1)]) (.cons p2 (.cons p3 (.cons p29297 .nil))) (by decide +kernel)
private theorem p3110292607 : Nat.Prime 3110292607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (983, 1), (527347, 1)]) (.cons p2 (.cons p3 (.cons p983 (.cons p527347 .nil)))) (by decide +kernel)
private theorem p394507 : Nat.Prime 394507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p101 .nil))))) (by decide +kernel)
private theorem p3110293189 : Nat.Prime 3110293189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (73, 1), (394507, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p394507 .nil)))) (by decide +kernel)
private theorem row13941 : Covered 13941 13942 :=
  one (certified_pair (j:=13941) (d:=291) p3110292607 p3110293189 (by decide +kernel))
private theorem p567653 : Nat.Prime 567653 :=
  certified_prime (a:=2) (f:=[(2, 2), (191, 1), (743, 1)]) (.cons p2 (.cons p191 (.cons p743 .nil))) (by decide +kernel)
private theorem p3110738441 : Nat.Prime 3110738441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (137, 1), (567653, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p567653 .nil)))) (by decide +kernel)
private theorem p29346601 : Nat.Prime 29346601 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (59, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p829 .nil))))) (by decide +kernel)
private theorem p3110739707 : Nat.Prime 3110739707 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (29346601, 1)]) (.cons p2 (.cons p53 (.cons p29346601 .nil))) (by decide +kernel)
private theorem row13942 : Covered 13942 13943 :=
  one (certified_pair (j:=13942) (d:=633) p3110738441 p3110739707 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p3111184793 : Nat.Prime 3111184793 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (281, 1), (3167, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p281 (.cons p3167 .nil))))) (by decide +kernel)
private theorem p8081 : Nat.Prime 8081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p4040501 : Nat.Prime 4040501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (8081, 1)]) (.cons p2 (.cons p5 (.cons p8081 .nil))) (by decide +kernel)
private theorem p3111185771 : Nat.Prime 3111185771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (4040501, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p4040501 .nil))))) (by decide +kernel)
private theorem row13943 : Covered 13943 13944 :=
  one (certified_pair (j:=13943) (d:=489) p3111184793 p3111185771 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p331589 : Nat.Prime 331589 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (4363, 1)]) (.cons p2 (.cons p19 (.cons p4363 .nil))) (by decide +kernel)
private theorem p3111631177 : Nat.Prime 3111631177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (23, 1), (331589, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p331589 .nil))))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1073717 : Nat.Prime 1073717 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (31, 1), (1237, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p3111631867 : Nat.Prime 3111631867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (1073717, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p1073717 .nil))))) (by decide +kernel)
private theorem row13944 : Covered 13944 13945 :=
  one (certified_pair (j:=13944) (d:=345) p3111631177 p3111631867 (by decide +kernel))
private theorem p35771 : Nat.Prime 35771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5365651 : Nat.Prime 5365651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (35771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p35771 .nil)))) (by decide +kernel)
private theorem p3112077581 : Nat.Prime 3112077581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (5365651, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p5365651 .nil)))) (by decide +kernel)
private theorem p54941 : Nat.Prime 54941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1556039003 : Nat.Prime 1556039003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 2), (54941, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p54941 .nil)))) (by decide +kernel)
private theorem p3112078007 : Nat.Prime 3112078007 :=
  certified_prime (a:=5) (f:=[(2, 1), (1556039003, 1)]) (.cons p2 (.cons p1556039003 .nil)) (by decide +kernel)
private theorem row13945 : Covered 13945 13946 :=
  one (certified_pair (j:=13945) (d:=213) p3112077581 p3112078007 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2126041 : Nat.Prime 2126041 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2531 .nil))))) (by decide +kernel)
private theorem p778131007 : Nat.Prime 778131007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (2126041, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2126041 .nil)))) (by decide +kernel)
private theorem p3112524029 : Nat.Prime 3112524029 :=
  certified_prime (a:=2) (f:=[(2, 2), (778131007, 1)]) (.cons p2 (.cons p778131007 .nil)) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p8021969 : Nat.Prime 8021969 :=
  certified_prime (a:=3) (f:=[(2, 4), (139, 1), (3607, 1)]) (.cons p2 (.cons p139 (.cons p3607 .nil))) (by decide +kernel)
private theorem p16043939 : Nat.Prime 16043939 :=
  certified_prime (a:=2) (f:=[(2, 1), (8021969, 1)]) (.cons p2 (.cons p8021969 .nil)) (by decide +kernel)
private theorem p3112524167 : Nat.Prime 3112524167 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (16043939, 1)]) (.cons p2 (.cons p97 (.cons p16043939 .nil))) (by decide +kernel)
private theorem row13946 : Covered 13946 13947 :=
  one (certified_pair (j:=13946) (d:=69) p3112524029 p3112524167 (by decide +kernel))
private theorem p1965259 : Nat.Prime 1965259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (47, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 (.cons p101 .nil))))) (by decide +kernel)
private theorem p3112970257 : Nat.Prime 3112970257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (1965259, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1965259 .nil)))) (by decide +kernel)
private theorem p1250189 : Nat.Prime 1250189 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (107, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p107 (.cons p127 .nil)))) (by decide +kernel)
private theorem p3112970611 : Nat.Prime 3112970611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (1250189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p1250189 .nil))))) (by decide +kernel)
private theorem row13947 : Covered 13947 13948 :=
  one (certified_pair (j:=13947) (d:=177) p3112970257 p3112970611 (by decide +kernel))
private theorem p13291 : Nat.Prime 13291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 .nil)))) (by decide +kernel)
private theorem p3113416751 : Nat.Prime 3113416751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (937, 1), (13291, 1)]) (.cons p2 (.cons p5 (.cons p937 (.cons p13291 .nil)))) (by decide +kernel)
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p3113416853 : Nat.Prime 3113416853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (757, 1), (11299, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p757 (.cons p11299 .nil))))) (by decide +kernel)
private theorem row13948 : Covered 13948 13949 :=
  one (certified_pair (j:=13948) (d:=51) p3113416751 p3113416853 (by decide +kernel))
private theorem p3113862767 : Nat.Prime 3113862767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1), (31, 1), (97, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p31 (.cons p97 (.cons p229 .nil))))))) (by decide +kernel)
private theorem p248473 : Nat.Prime 248473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p3113863637 : Nat.Prime 3113863637 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (241, 1), (248473, 1)]) (.cons p2 (.cons p13 (.cons p241 (.cons p248473 .nil)))) (by decide +kernel)
private theorem row13949 : Covered 13949 13950 :=
  one (certified_pair (j:=13949) (d:=435) p3113862767 p3113863637 (by decide +kernel))
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p220873 : Nat.Prime 220873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (9203, 1)]) (.cons p2 (.cons p3 (.cons p9203 .nil))) (by decide +kernel)
private theorem p3114309301 : Nat.Prime 3114309301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (47, 1), (220873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p220873 .nil))))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p43913 : Nat.Prime 43913 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (499, 1)]) (.cons p2 (.cons p11 (.cons p499 .nil))) (by decide +kernel)
private theorem p519051661 : Nat.Prime 519051661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (197, 1), (43913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p43913 .nil))))) (by decide +kernel)
private theorem p3114309967 : Nat.Prime 3114309967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (519051661, 1)]) (.cons p2 (.cons p3 (.cons p519051661 .nil))) (by decide +kernel)
private theorem row13950 : Covered 13950 13951 :=
  one (certified_pair (j:=13950) (d:=333) p3114309301 p3114309967 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p27617 : Nat.Prime 27617 :=
  certified_prime (a:=3) (f:=[(2, 5), (863, 1)]) (.cons p2 (.cons p863 .nil)) (by decide +kernel)
private theorem p40983629 : Nat.Prime 40983629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (27617, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p27617 .nil)))) (by decide +kernel)
private theorem p1557377903 : Nat.Prime 1557377903 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (40983629, 1)]) (.cons p2 (.cons p19 (.cons p40983629 .nil))) (by decide +kernel)
private theorem p3114755807 : Nat.Prime 3114755807 :=
  certified_prime (a:=5) (f:=[(2, 1), (1557377903, 1)]) (.cons p2 (.cons p1557377903 .nil)) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p3114756389 : Nat.Prime 3114756389 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (251, 1), (4451, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p251 (.cons p4451 .nil))))) (by decide +kernel)
private theorem row13951 : Covered 13951 13952 :=
  one (certified_pair (j:=13951) (d:=291) p3114755807 p3114756389 (by decide +kernel))
private theorem p32831 : Nat.Prime 32831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3115202267 : Nat.Prime 3115202267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (227, 1), (32831, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p227 (.cons p32831 .nil))))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p3115202921 : Nat.Prime 3115202921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (89, 1), (269, 1), (3253, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p269 (.cons p3253 .nil))))) (by decide +kernel)
private theorem row13952 : Covered 13952 13953 :=
  one (certified_pair (j:=13952) (d:=327) p3115202267 p3115202921 (by decide +kernel))
private theorem p47206801 : Nat.Prime 47206801 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 4), (5, 2), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p3115648867 : Nat.Prime 3115648867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (47206801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47206801 .nil)))) (by decide +kernel)
private theorem p1545461 : Nat.Prime 1545461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (19, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3115649377 : Nat.Prime 3115649377 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (1545461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1545461 .nil)))) (by decide +kernel)
private theorem row13953 : Covered 13953 13954 :=
  one (certified_pair (j:=13953) (d:=255) p3115648867 p3115649377 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p128467 : Nat.Prime 128467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3116095553 : Nat.Prime 3116095553 :=
  certified_prime (a:=3) (f:=[(2, 6), (379, 1), (128467, 1)]) (.cons p2 (.cons p379 (.cons p128467 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p5193493 : Nat.Prime 5193493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (31, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p607 .nil))))) (by decide +kernel)
private theorem p311609581 : Nat.Prime 311609581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5193493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5193493 .nil)))) (by decide +kernel)
private theorem p3116095811 : Nat.Prime 3116095811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (311609581, 1)]) (.cons p2 (.cons p5 (.cons p311609581 .nil))) (by decide +kernel)
private theorem row13954 : Covered 13954 13955 :=
  one (certified_pair (j:=13954) (d:=129) p3116095553 p3116095811 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3116541959 : Nat.Prime 3116541959 :=
  certified_prime (a:=11) (f:=[(2, 1), (277, 1), (1451, 1), (3877, 1)]) (.cons p2 (.cons p277 (.cons p1451 (.cons p3877 .nil)))) (by decide +kernel)
private theorem p61543 : Nat.Prime 61543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 .nil)))) (by decide +kernel)
private theorem p615431 : Nat.Prime 615431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (61543, 1)]) (.cons p2 (.cons p5 (.cons p61543 .nil))) (by decide +kernel)
private theorem p779135647 : Nat.Prime 779135647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (211, 1), (615431, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p615431 .nil)))) (by decide +kernel)
private theorem p3116542589 : Nat.Prime 3116542589 :=
  certified_prime (a:=2) (f:=[(2, 2), (779135647, 1)]) (.cons p2 (.cons p779135647 .nil)) (by decide +kernel)
private theorem row13955 : Covered 13955 13956 :=
  one (certified_pair (j:=13955) (d:=315) p3116541959 p3116542589 (by decide +kernel))
private theorem p19993 : Nat.Prime 19993 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p32468633 : Nat.Prime 32468633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (19993, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p19993 .nil)))) (by decide +kernel)
private theorem p3116988769 : Nat.Prime 3116988769 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (32468633, 1)]) (.cons p2 (.cons p3 (.cons p32468633 .nil))) (by decide +kernel)
private theorem p44029 : Nat.Prime 44029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1223, 1)]) (.cons p2 (.cons p3 (.cons p1223 .nil))) (by decide +kernel)
private theorem p3116989027 : Nat.Prime 3116989027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (19, 1), (23, 1), (44029, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p44029 .nil))))) (by decide +kernel)
private theorem row13956 : Covered 13956 13957 :=
  one (certified_pair (j:=13956) (d:=129) p3116988769 p3116989027 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p62348711 : Nat.Prime 62348711 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (43, 1), (61, 1), (2377, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p61 (.cons p2377 .nil))))) (by decide +kernel)
private theorem p3117435551 : Nat.Prime 3117435551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (62348711, 1)]) (.cons p2 (.cons p5 (.cons p62348711 .nil))) (by decide +kernel)
private theorem p27917 : Nat.Prime 27917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (997, 1)]) (.cons p2 (.cons p7 (.cons p997 .nil))) (by decide +kernel)
private theorem p3117435557 : Nat.Prime 3117435557 :=
  certified_prime (a:=2) (f:=[(2, 2), (27917, 2)]) (.cons p2 (.cons p27917 .nil)) (by decide +kernel)
private theorem row13957 : Covered 13957 13958 :=
  one (certified_pair (j:=13957) (d:=3) p3117435551 p3117435557 (by decide +kernel))
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p202381 : Nat.Prime 202381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3373 .nil)))) (by decide +kernel)
private theorem p3117881687 : Nat.Prime 3117881687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7703, 1), (202381, 1)]) (.cons p2 (.cons p7703 (.cons p202381 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p61487 : Nat.Prime 61487 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (433, 1)]) (.cons p2 (.cons p71 (.cons p433 .nil))) (by decide +kernel)
private theorem p3117882797 : Nat.Prime 3117882797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1811, 1), (61487, 1)]) (.cons p2 (.cons p7 (.cons p1811 (.cons p61487 .nil)))) (by decide +kernel)
private theorem row13958 : Covered 13958 13959 :=
  one (certified_pair (j:=13958) (d:=555) p3117881687 p3117882797 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3118328821 : Nat.Prime 3118328821 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (29, 1), (107, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p107 (.cons p1861 .nil)))))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p32323 : Nat.Prime 32323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5387, 1)]) (.cons p2 (.cons p3 (.cons p5387 .nil))) (by decide +kernel)
private theorem p3118329103 : Nat.Prime 3118329103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2297, 1), (32323, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2297 (.cons p32323 .nil))))) (by decide +kernel)
private theorem row13959 : Covered 13959 13960 :=
  one (certified_pair (j:=13959) (d:=141) p3118328821 p3118329103 (by decide +kernel))
private theorem p44553937 : Nat.Prime 44553937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (19, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p997 .nil))))) (by decide +kernel)
private theorem p3118775591 : Nat.Prime 3118775591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (44553937, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p44553937 .nil)))) (by decide +kernel)
private theorem p290497 : Nat.Prime 290497 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p70881269 : Nat.Prime 70881269 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (290497, 1)]) (.cons p2 (.cons p61 (.cons p290497 .nil))) (by decide +kernel)
private theorem p3118775837 : Nat.Prime 3118775837 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (70881269, 1)]) (.cons p2 (.cons p11 (.cons p70881269 .nil))) (by decide +kernel)
private theorem row13960 : Covered 13960 13961 :=
  one (certified_pair (j:=13960) (d:=123) p3118775591 p3118775837 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p3119222369 : Nat.Prime 3119222369 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (953, 1), (3527, 1)]) (.cons p2 (.cons p29 (.cons p953 (.cons p3527 .nil)))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p74377 : Nat.Prime 74377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p3119222627 : Nat.Prime 3119222627 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1613, 1), (74377, 1)]) (.cons p2 (.cons p13 (.cons p1613 (.cons p74377 .nil)))) (by decide +kernel)
private theorem row13961 : Covered 13961 13962 :=
  one (certified_pair (j:=13961) (d:=129) p3119222369 p3119222627 (by decide +kernel))
private theorem p519944851 : Nat.Prime 519944851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (719, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p719 (.cons p1607 .nil))))) (by decide +kernel)
private theorem p3119669107 : Nat.Prime 3119669107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (519944851, 1)]) (.cons p2 (.cons p3 (.cons p519944851 .nil))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p3119669521 : Nat.Prime 3119669521 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (479, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p479 (.cons p2467 .nil)))))) (by decide +kernel)
private theorem row13962 : Covered 13962 13963 :=
  one (certified_pair (j:=13962) (d:=207) p3119669107 p3119669521 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p1205609 : Nat.Prime 1205609 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (4073, 1)]) (.cons p2 (.cons p37 (.cons p4073 .nil))) (by decide +kernel)
private theorem p3120116093 : Nat.Prime 3120116093 :=
  certified_prime (a:=2) (f:=[(2, 2), (647, 1), (1205609, 1)]) (.cons p2 (.cons p647 (.cons p1205609 .nil))) (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p4052099 : Nat.Prime 4052099 :=
  certified_prime (a:=2) (f:=[(2, 1), (313, 1), (6473, 1)]) (.cons p2 (.cons p313 (.cons p6473 .nil))) (by decide +kernel)
private theorem p3120116231 : Nat.Prime 3120116231 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (4052099, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p4052099 .nil))))) (by decide +kernel)
private theorem row13963 : Covered 13963 13964 :=
  one (certified_pair (j:=13963) (d:=69) p3120116093 p3120116231 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1537223 : Nat.Prime 1537223 :=
  certified_prime (a:=5) (f:=[(2, 1), (719, 1), (1069, 1)]) (.cons p2 (.cons p719 (.cons p1069 .nil))) (by decide +kernel)
private theorem p3120562691 : Nat.Prime 3120562691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (1537223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p1537223 .nil))))) (by decide +kernel)
private theorem p14011 : Nat.Prime 14011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 .nil)))) (by decide +kernel)
private theorem p140111 : Nat.Prime 140111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (14011, 1)]) (.cons p2 (.cons p5 (.cons p14011 .nil))) (by decide +kernel)
private theorem p280223 : Nat.Prime 280223 :=
  certified_prime (a:=5) (f:=[(2, 1), (140111, 1)]) (.cons p2 (.cons p140111 .nil)) (by decide +kernel)
private theorem p48758803 : Nat.Prime 48758803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (280223, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p280223 .nil)))) (by decide +kernel)
private theorem p3120563393 : Nat.Prime 3120563393 :=
  certified_prime (a:=3) (f:=[(2, 6), (48758803, 1)]) (.cons p2 (.cons p48758803 .nil)) (by decide +kernel)
private theorem row13964 : Covered 13964 13965 :=
  one (certified_pair (j:=13964) (d:=351) p3120562691 p3120563393 (by decide +kernel))
private theorem p23431 : Nat.Prime 23431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 .nil))))) (by decide +kernel)
private theorem p3121009201 : Nat.Prime 3121009201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 2), (37, 1), (23431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p23431 .nil))))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p264179 : Nat.Prime 264179 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (5743, 1)]) (.cons p2 (.cons p23 (.cons p5743 .nil))) (by decide +kernel)
private theorem p3121010707 : Nat.Prime 3121010707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (179, 1), (264179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 (.cons p264179 .nil))))) (by decide +kernel)
private theorem row13965 : Covered 13965 13966 :=
  one (certified_pair (j:=13965) (d:=753) p3121009201 p3121010707 (by decide +kernel))
private theorem p13411 : Nat.Prime 13411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p160933 : Nat.Prime 160933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13411, 1)]) (.cons p2 (.cons p3 (.cons p13411 .nil))) (by decide +kernel)
private theorem p3121456469 : Nat.Prime 3121456469 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (373, 1), (160933, 1)]) (.cons p2 (.cons p13 (.cons p373 (.cons p160933 .nil)))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p120056051 : Nat.Prime 120056051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (613, 1), (3917, 1)]) (.cons p2 (.cons p5 (.cons p613 (.cons p3917 .nil)))) (by decide +kernel)
private theorem p3121457327 : Nat.Prime 3121457327 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (120056051, 1)]) (.cons p2 (.cons p13 (.cons p120056051 .nil))) (by decide +kernel)
private theorem row13966 : Covered 13966 13967 :=
  one (certified_pair (j:=13966) (d:=429) p3121456469 p3121457327 (by decide +kernel))
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p49031 : Nat.Prime 49031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (4903, 1)]) (.cons p2 (.cons p5 (.cons p4903 .nil))) (by decide +kernel)
private theorem p2059303 : Nat.Prime 2059303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (49031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p49031 .nil)))) (by decide +kernel)
private theorem p3121903349 : Nat.Prime 3121903349 :=
  certified_prime (a:=2) (f:=[(2, 2), (379, 1), (2059303, 1)]) (.cons p2 (.cons p379 (.cons p2059303 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p3121904399 : Nat.Prime 3121904399 :=
  certified_prime (a:=11) (f:=[(2, 1), (83, 1), (4283, 1), (4391, 1)]) (.cons p2 (.cons p83 (.cons p4283 (.cons p4391 .nil)))) (by decide +kernel)
private theorem row13967 : Covered 13967 13968 :=
  one (certified_pair (j:=13967) (d:=525) p3121903349 p3121904399 (by decide +kernel))
private theorem p114649 : Nat.Prime 114649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p281 .nil)))) (by decide +kernel)
private theorem p3122350867 : Nat.Prime 3122350867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (89, 1), (114649, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 (.cons p114649 .nil))))) (by decide +kernel)
private theorem p9292711 : Nat.Prime 9292711 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p19 (.cons p137 .nil))))))) (by decide +kernel)
private theorem p3122350897 : Nat.Prime 3122350897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (9292711, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9292711 .nil)))) (by decide +kernel)
private theorem row13968 : Covered 13968 13969 :=
  one (certified_pair (j:=13968) (d:=15) p3122350867 p3122350897 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p997699 : Nat.Prime 997699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (12791, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p12791 .nil)))) (by decide +kernel)
private theorem p3122797871 : Nat.Prime 3122797871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (313, 1), (997699, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p997699 .nil)))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3122797973 : Nat.Prime 3122797973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (1123, 1), (5227, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1123 (.cons p5227 .nil))))) (by decide +kernel)
private theorem row13969 : Covered 13969 13970 :=
  one (certified_pair (j:=13969) (d:=51) p3122797871 p3122797973 (by decide +kernel))
private theorem p10973 : Nat.Prime 10973 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p211 .nil))) (by decide +kernel)
private theorem p28463 : Nat.Prime 28463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3123244991 : Nat.Prime 3123244991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (10973, 1), (28463, 1)]) (.cons p2 (.cons p5 (.cons p10973 (.cons p28463 .nil)))) (by decide +kernel)
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p27943 : Nat.Prime 27943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4657, 1)]) (.cons p2 (.cons p3 (.cons p4657 .nil))) (by decide +kernel)
private theorem p3123244997 : Nat.Prime 3123244997 :=
  certified_prime (a:=2) (f:=[(2, 2), (27943, 2)]) (.cons p2 (.cons p27943 .nil)) (by decide +kernel)
private theorem row13970 : Covered 13970 13971 :=
  one (certified_pair (j:=13970) (d:=3) p3123244991 p3123244997 (by decide +kernel))
private theorem p81017 : Nat.Prime 81017 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p24791203 : Nat.Prime 24791203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (81017, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p81017 .nil)))) (by decide +kernel)
private theorem p3123691579 : Nat.Prime 3123691579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (24791203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24791203 .nil)))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11832169 : Nat.Prime 11832169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (109, 1), (4523, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p4523 .nil)))) (by decide +kernel)
private theorem p3123692617 : Nat.Prime 3123692617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (11832169, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11832169 .nil)))) (by decide +kernel)
private theorem row13971 : Covered 13971 13972 :=
  one (certified_pair (j:=13971) (d:=519) p3123691579 p3123692617 (by decide +kernel))
private theorem p28591 : Nat.Prime 28591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p953 .nil)))) (by decide +kernel)
private theorem p3124138571 : Nat.Prime 3124138571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (223, 1), (28591, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p223 (.cons p28591 .nil))))) (by decide +kernel)
private theorem p74441 : Nat.Prime 74441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p1861 .nil))) (by decide +kernel)
private theorem p390517487 : Nat.Prime 390517487 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (61, 1), (74441, 1)]) (.cons p2 (.cons p43 (.cons p61 (.cons p74441 .nil)))) (by decide +kernel)
private theorem p3124139897 : Nat.Prime 3124139897 :=
  certified_prime (a:=3) (f:=[(2, 3), (390517487, 1)]) (.cons p2 (.cons p390517487 .nil)) (by decide +kernel)
private theorem row13972 : Covered 13972 13973 :=
  one (certified_pair (j:=13972) (d:=663) p3124138571 p3124139897 (by decide +kernel))
private theorem p2349313 : Nat.Prime 2349313 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p3124586291 : Nat.Prime 3124586291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (2349313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p2349313 .nil))))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p2471983 : Nat.Prime 2471983 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (6983, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p6983 .nil)))) (by decide +kernel)
private theorem p3124586513 : Nat.Prime 3124586513 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (2471983, 1)]) (.cons p2 (.cons p79 (.cons p2471983 .nil))) (by decide +kernel)
private theorem row13973 : Covered 13973 13974 :=
  one (certified_pair (j:=13973) (d:=111) p3124586291 p3124586513 (by decide +kernel))
private theorem p11939 : Nat.Prime 11939 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p47 (.cons p127 .nil))) (by decide +kernel)
private theorem p3125033251 : Nat.Prime 3125033251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (349, 1), (11939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p11939 .nil))))) (by decide +kernel)
private theorem p387529 : Nat.Prime 387529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (67, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p241 .nil)))) (by decide +kernel)
private theorem p32552437 : Nat.Prime 32552437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (387529, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p387529 .nil)))) (by decide +kernel)
private theorem p3125033953 : Nat.Prime 3125033953 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (32552437, 1)]) (.cons p2 (.cons p3 (.cons p32552437 .nil))) (by decide +kernel)
private theorem row13974 : Covered 13974 13975 :=
  one (certified_pair (j:=13974) (d:=351) p3125033251 p3125033953 (by decide +kernel))
private theorem p12049 : Nat.Prime 12049 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p48197 : Nat.Prime 48197 :=
  certified_prime (a:=2) (f:=[(2, 2), (12049, 1)]) (.cons p2 (.cons p12049 .nil)) (by decide +kernel)
private theorem p4048549 : Nat.Prime 4048549 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (48197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p48197 .nil)))) (by decide +kernel)
private theorem p3125479829 : Nat.Prime 3125479829 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (4048549, 1)]) (.cons p2 (.cons p193 (.cons p4048549 .nil))) (by decide +kernel)
private theorem p50359 : Nat.Prime 50359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p109 .nil))))) (by decide +kernel)
private theorem p3625849 : Nat.Prime 3625849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (50359, 1)]) (.cons p2 (.cons p3 (.cons p50359 .nil))) (by decide +kernel)
private theorem p3125481839 : Nat.Prime 3125481839 :=
  certified_prime (a:=7) (f:=[(2, 1), (431, 1), (3625849, 1)]) (.cons p2 (.cons p431 (.cons p3625849 .nil))) (by decide +kernel)
private theorem row13975 : Covered 13975 13976 :=
  one (certified_pair (j:=13975) (d:=1005) p3125479829 p3125481839 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p234187 : Nat.Prime 234187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p3125928077 : Nat.Prime 3125928077 :=
  certified_prime (a:=3) (f:=[(2, 2), (47, 1), (71, 1), (234187, 1)]) (.cons p2 (.cons p47 (.cons p71 (.cons p234187 .nil)))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p198901 : Nat.Prime 198901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1562964059 : Nat.Prime 1562964059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3929, 1), (198901, 1)]) (.cons p2 (.cons p3929 (.cons p198901 .nil))) (by decide +kernel)
private theorem p3125928119 : Nat.Prime 3125928119 :=
  certified_prime (a:=13) (f:=[(2, 1), (1562964059, 1)]) (.cons p2 (.cons p1562964059 .nil)) (by decide +kernel)
private theorem row13976 : Covered 13976 13977 :=
  one (certified_pair (j:=13976) (d:=21) p3125928077 p3125928119 (by decide +kernel))
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p260531269 : Nat.Prime 260531269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (149, 1), (7669, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 (.cons p7669 .nil))))) (by decide +kernel)
private theorem p3126375229 : Nat.Prime 3126375229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (260531269, 1)]) (.cons p2 (.cons p3 (.cons p260531269 .nil))) (by decide +kernel)
private theorem p8971 : Nat.Prime 8971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p3126375559 : Nat.Prime 3126375559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (1019, 1), (8971, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1019 (.cons p8971 .nil))))) (by decide +kernel)
private theorem row13977 : Covered 13977 13978 :=
  one (certified_pair (j:=13977) (d:=165) p3126375229 p3126375559 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3126822131 : Nat.Prime 3126822131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (1303, 1), (7741, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1303 (.cons p7741 .nil))))) (by decide +kernel)
private theorem p80989 : Nat.Prime 80989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p397 .nil)))) (by decide +kernel)
private theorem p3126823313 : Nat.Prime 3126823313 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (127, 1), (80989, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p80989 .nil)))) (by decide +kernel)
private theorem row13978 : Covered 13978 13979 :=
  one (certified_pair (j:=13978) (d:=591) p3126822131 p3126823313 (by decide +kernel))
private theorem p11413393 : Nat.Prime 11413393 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (71, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p197 .nil))))) (by decide +kernel)
private theorem p3127269683 : Nat.Prime 3127269683 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (11413393, 1)]) (.cons p2 (.cons p137 (.cons p11413393 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p345937 : Nat.Prime 345937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7207, 1)]) (.cons p2 (.cons p3 (.cons p7207 .nil))) (by decide +kernel)
private theorem p3127270481 : Nat.Prime 3127270481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (113, 1), (345937, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p345937 .nil)))) (by decide +kernel)
private theorem row13979 : Covered 13979 13980 :=
  one (certified_pair (j:=13979) (d:=399) p3127269683 p3127270481 (by decide +kernel))
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p74469463 : Nat.Prime 74469463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2791, 1), (4447, 1)]) (.cons p2 (.cons p3 (.cons p2791 (.cons p4447 .nil)))) (by decide +kernel)
private theorem p3127717447 : Nat.Prime 3127717447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (74469463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p74469463 .nil)))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p3127717501 : Nat.Prime 3127717501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 4), (101, 1), (4129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p4129 .nil))))) (by decide +kernel)
private theorem row13980 : Covered 13980 13981 :=
  one (certified_pair (j:=13980) (d:=27) p3127717447 p3127717501 (by decide +kernel))
private theorem p21647 : Nat.Prime 21647 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (137, 1)]) (.cons p2 (.cons p79 (.cons p137 .nil))) (by decide +kernel)
private theorem p17187719 : Nat.Prime 17187719 :=
  certified_prime (a:=17) (f:=[(2, 1), (397, 1), (21647, 1)]) (.cons p2 (.cons p397 (.cons p21647 .nil))) (by decide +kernel)
private theorem p3128164859 : Nat.Prime 3128164859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (17187719, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17187719 .nil)))) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p117037 : Nat.Prime 117037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3251, 1)]) (.cons p2 (.cons p3 (.cons p3251 .nil))) (by decide +kernel)
private theorem p3128164937 : Nat.Prime 3128164937 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (257, 1), (117037, 1)]) (.cons p2 (.cons p13 (.cons p257 (.cons p117037 .nil)))) (by decide +kernel)
private theorem row13981 : Covered 13981 13982 :=
  one (certified_pair (j:=13981) (d:=39) p3128164859 p3128164937 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p436957 : Nat.Prime 436957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2801 .nil)))) (by decide +kernel)
private theorem p156430607 : Nat.Prime 156430607 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (436957, 1)]) (.cons p2 (.cons p179 (.cons p436957 .nil))) (by decide +kernel)
private theorem p3128612141 : Nat.Prime 3128612141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (156430607, 1)]) (.cons p2 (.cons p5 (.cons p156430607 .nil))) (by decide +kernel)
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p18443 : Nat.Prime 18443 :=
  certified_prime (a:=2) (f:=[(2, 1), (9221, 1)]) (.cons p2 (.cons p9221 .nil)) (by decide +kernel)
private theorem p36887 : Nat.Prime 36887 :=
  certified_prime (a:=5) (f:=[(2, 1), (18443, 1)]) (.cons p2 (.cons p18443 .nil)) (by decide +kernel)
private theorem p663967 : Nat.Prime 663967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (36887, 1)]) (.cons p2 (.cons p3 (.cons p36887 .nil))) (by decide +kernel)
private theorem p50461493 : Nat.Prime 50461493 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (663967, 1)]) (.cons p2 (.cons p19 (.cons p663967 .nil))) (by decide +kernel)
private theorem p3128612567 : Nat.Prime 3128612567 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (50461493, 1)]) (.cons p2 (.cons p31 (.cons p50461493 .nil))) (by decide +kernel)
private theorem row13982 : Covered 13982 13983 :=
  one (certified_pair (j:=13982) (d:=213) p3128612141 p3128612567 (by decide +kernel))
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p214967 : Nat.Prime 214967 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (5657, 1)]) (.cons p2 (.cons p19 (.cons p5657 .nil))) (by decide +kernel)
private theorem p3129059653 : Nat.Prime 3129059653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1213, 1), (214967, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p214967 .nil)))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p148367 : Nat.Prime 148367 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2393, 1)]) (.cons p2 (.cons p31 (.cons p2393 .nil))) (by decide +kernel)
private theorem p3129060031 : Nat.Prime 3129060031 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (37, 1), (148367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 (.cons p148367 .nil)))))) (by decide +kernel)
private theorem row13983 : Covered 13983 13984 :=
  one (certified_pair (j:=13983) (d:=189) p3129059653 p3129060031 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14303 : Nat.Prime 14303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7151, 1)]) (.cons p2 (.cons p7151 .nil)) (by decide +kernel)
private theorem p286061 : Nat.Prime 286061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (14303, 1)]) (.cons p2 (.cons p5 (.cons p14303 .nil))) (by decide +kernel)
private theorem p3129507341 : Nat.Prime 3129507341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (547, 1), (286061, 1)]) (.cons p2 (.cons p5 (.cons p547 (.cons p286061 .nil)))) (by decide +kernel)
private theorem p26521249 : Nat.Prime 26521249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1), (79, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 (.cons p269 .nil))))) (by decide +kernel)
private theorem p3129507383 : Nat.Prime 3129507383 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (26521249, 1)]) (.cons p2 (.cons p59 (.cons p26521249 .nil))) (by decide +kernel)
private theorem row13984 : Covered 13984 13985 :=
  one (certified_pair (j:=13984) (d:=21) p3129507341 p3129507383 (by decide +kernel))
private theorem p46549 : Nat.Prime 46549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p3129954761 : Nat.Prime 3129954761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 2), (46549, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p46549 .nil)))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p3129955067 : Nat.Prime 3129955067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (83, 1), (97, 1), (3967, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p97 (.cons p3967 .nil))))) (by decide +kernel)
private theorem row13985 : Covered 13985 13986 :=
  one (certified_pair (j:=13985) (d:=153) p3129954761 p3129955067 (by decide +kernel))
private theorem p5671019 : Nat.Prime 5671019 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (113, 1), (1091, 1)]) (.cons p2 (.cons p23 (.cons p113 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p3130402489 : Nat.Prime 3130402489 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (23, 1), (5671019, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5671019 .nil)))) (by decide +kernel)
private theorem p7537 : Nat.Prime 7537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p3130402507 : Nat.Prime 3130402507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1), (31, 1), (7537, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p31 (.cons p7537 .nil))))))) (by decide +kernel)
private theorem row13986 : Covered 13986 13987 :=
  one (certified_pair (j:=13986) (d:=9) p3130402489 p3130402507 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p25111 : Nat.Prime 25111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p301333 : Nat.Prime 301333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (25111, 1)]) (.cons p2 (.cons p3 (.cons p25111 .nil))) (by decide +kernel)
private theorem p3130849871 : Nat.Prime 3130849871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1039, 1), (301333, 1)]) (.cons p2 (.cons p5 (.cons p1039 (.cons p301333 .nil)))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p31151 : Nat.Prime 31151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p62303 : Nat.Prime 62303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31151, 1)]) (.cons p2 (.cons p31151 .nil)) (by decide +kernel)
private theorem p3130850357 : Nat.Prime 3130850357 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (739, 1), (62303, 1)]) (.cons p2 (.cons p17 (.cons p739 (.cons p62303 .nil)))) (by decide +kernel)
private theorem row13987 : Covered 13987 13988 :=
  one (certified_pair (j:=13987) (d:=243) p3130849871 p3130850357 (by decide +kernel))
private theorem p184259 : Nat.Prime 184259 :=
  certified_prime (a:=2) (f:=[(2, 1), (181, 1), (509, 1)]) (.cons p2 (.cons p181 (.cons p509 .nil))) (by decide +kernel)
private theorem p3131297447 : Nat.Prime 3131297447 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (293, 1), (184259, 1)]) (.cons p2 (.cons p29 (.cons p293 (.cons p184259 .nil)))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p23831 : Nat.Prime 23831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p2383 .nil))) (by decide +kernel)
private theorem p3131298077 : Nat.Prime 3131298077 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (307, 1), (23831, 1)]) (.cons p2 (.cons p107 (.cons p307 (.cons p23831 .nil)))) (by decide +kernel)
private theorem row13988 : Covered 13988 13989 :=
  one (certified_pair (j:=13988) (d:=315) p3131297447 p3131298077 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p16311173 : Nat.Prime 16311173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1109, 1), (3677, 1)]) (.cons p2 (.cons p1109 (.cons p3677 .nil))) (by decide +kernel)
private theorem p3131745217 : Nat.Prime 3131745217 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (16311173, 1)]) (.cons p2 (.cons p3 (.cons p16311173 .nil))) (by decide +kernel)
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p74565373 : Nat.Prime 74565373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (67, 1), (13249, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p13249 .nil))))) (by decide +kernel)
private theorem p3131745667 : Nat.Prime 3131745667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (74565373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p74565373 .nil)))) (by decide +kernel)
private theorem row13989 : Covered 13989 13990 :=
  one (certified_pair (j:=13989) (d:=225) p3131745217 p3131745667 (by decide +kernel))
private theorem p2160133 : Nat.Prime 2160133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (61, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p227 .nil))))) (by decide +kernel)
private theorem p3132192851 : Nat.Prime 3132192851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1), (2160133, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p2160133 .nil)))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p16231 : Nat.Prime 16231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p541 .nil)))) (by decide +kernel)
private theorem p3132193457 : Nat.Prime 3132193457 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1723, 1), (16231, 1)]) (.cons p2 (.cons p7 (.cons p1723 (.cons p16231 .nil)))) (by decide +kernel)
private theorem row13990 : Covered 13990 13991 :=
  one (certified_pair (j:=13990) (d:=303) p3132192851 p3132193457 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p147571 : Nat.Prime 147571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4919 .nil)))) (by decide +kernel)
private theorem p885427 : Nat.Prime 885427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (147571, 1)]) (.cons p2 (.cons p3 (.cons p147571 .nil))) (by decide +kernel)
private theorem p3132640727 : Nat.Prime 3132640727 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (61, 1), (885427, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p885427 .nil)))) (by decide +kernel)
private theorem p184273 : Nat.Prime 184273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p349 .nil)))) (by decide +kernel)
private theorem p46068251 : Nat.Prime 46068251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (184273, 1)]) (.cons p2 (.cons p5 (.cons p184273 .nil))) (by decide +kernel)
private theorem p3132641069 : Nat.Prime 3132641069 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (46068251, 1)]) (.cons p2 (.cons p17 (.cons p46068251 .nil))) (by decide +kernel)
private theorem row13991 : Covered 13991 13992 :=
  one (certified_pair (j:=13991) (d:=171) p3132640727 p3132641069 (by decide +kernel))
private theorem p1462693 : Nat.Prime 1462693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1583 .nil))))) (by decide +kernel)
private theorem p3133088407 : Nat.Prime 3133088407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (1462693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1462693 .nil))))) (by decide +kernel)
private theorem p13054537 : Nat.Prime 13054537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (53, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p311 .nil))))) (by decide +kernel)
private theorem p52218149 : Nat.Prime 52218149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13054537, 1)]) (.cons p2 (.cons p13054537 .nil)) (by decide +kernel)
private theorem p3133088941 : Nat.Prime 3133088941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (52218149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p52218149 .nil)))) (by decide +kernel)
private theorem row13992 : Covered 13992 13993 :=
  one (certified_pair (j:=13992) (d:=267) p3133088407 p3133088941 (by decide +kernel))
private theorem p3114847 : Nat.Prime 3114847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (59, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p419 .nil))))) (by decide +kernel)
private theorem p3133536083 : Nat.Prime 3133536083 :=
  certified_prime (a:=2) (f:=[(2, 1), (503, 1), (3114847, 1)]) (.cons p2 (.cons p503 (.cons p3114847 .nil))) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p49331 : Nat.Prime 49331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4933, 1)]) (.cons p2 (.cons p5 (.cons p4933 .nil))) (by decide +kernel)
private theorem p98663 : Nat.Prime 98663 :=
  certified_prime (a:=5) (f:=[(2, 1), (49331, 1)]) (.cons p2 (.cons p49331 .nil)) (by decide +kernel)
private theorem p3133536881 : Nat.Prime 3133536881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (397, 1), (98663, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p98663 .nil)))) (by decide +kernel)
private theorem row13993 : Covered 13993 13994 :=
  one (certified_pair (j:=13993) (d:=399) p3133536083 p3133536881 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p3133984223 : Nat.Prime 3133984223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (43, 1), (401, 1), (4783, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p401 (.cons p4783 .nil))))) (by decide +kernel)
private theorem p15809 : Nat.Prime 15809 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (19, 1)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p379417 : Nat.Prime 379417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (15809, 1)]) (.cons p2 (.cons p3 (.cons p15809 .nil))) (by decide +kernel)
private theorem p3133984421 : Nat.Prime 3133984421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (59, 1), (379417, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p379417 .nil))))) (by decide +kernel)
private theorem row13994 : Covered 13994 13995 :=
  one (certified_pair (j:=13994) (d:=99) p3133984223 p3133984421 (by decide +kernel))
private theorem p27495019 : Nat.Prime 27495019 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (61, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p491 .nil))))) (by decide +kernel)
private theorem p3134432167 : Nat.Prime 3134432167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (27495019, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p27495019 .nil)))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p52240537 : Nat.Prime 52240537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (311, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p3134432221 : Nat.Prime 3134432221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (52240537, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p52240537 .nil)))) (by decide +kernel)
private theorem row13995 : Covered 13995 13996 :=
  one (certified_pair (j:=13995) (d:=27) p3134432167 p3134432221 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p68149567 : Nat.Prime 68149567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (61, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p1217 .nil))))) (by decide +kernel)
private theorem p3134880083 : Nat.Prime 3134880083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (68149567, 1)]) (.cons p2 (.cons p23 (.cons p68149567 .nil))) (by decide +kernel)
private theorem p19753 : Nat.Prime 19753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p823 .nil))) (by decide +kernel)
private theorem p3134880113 : Nat.Prime 3134880113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (109, 1), (19753, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p109 (.cons p19753 .nil))))) (by decide +kernel)
private theorem row13996 : Covered 13996 13997 :=
  one (certified_pair (j:=13996) (d:=15) p3134880083 p3134880113 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p272353 : Nat.Prime 272353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p2837 .nil))) (by decide +kernel)
private theorem p3135327737 : Nat.Prime 3135327737 :=
  certified_prime (a:=3) (f:=[(2, 3), (1439, 1), (272353, 1)]) (.cons p2 (.cons p1439 (.cons p272353 .nil))) (by decide +kernel)
private theorem p27793 : Nat.Prime 27793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p3135328331 : Nat.Prime 3135328331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (389, 1), (27793, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p389 (.cons p27793 .nil))))) (by decide +kernel)
private theorem row13997 : Covered 13997 13998 :=
  one (certified_pair (j:=13997) (d:=297) p3135327737 p3135328331 (by decide +kernel))
private theorem p3135775627 : Nat.Prime 3135775627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1), (89, 1), (149, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p89 (.cons p149 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p57331 : Nat.Prime 57331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3135776377 : Nat.Prime 3135776377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (53, 1), (57331, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p53 (.cons p57331 .nil))))) (by decide +kernel)
private theorem row13998 : Covered 13998 13999 :=
  one (certified_pair (j:=13998) (d:=375) p3135775627 p3135776377 (by decide +kernel))
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3136223681 : Nat.Prime 3136223681 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (2801, 1), (3499, 1)]) (.cons p2 (.cons p5 (.cons p2801 (.cons p3499 .nil)))) (by decide +kernel)
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3136224323 : Nat.Prime 3136224323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (19, 2), (8059, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p8059 .nil))))) (by decide +kernel)
private theorem row13999 : Covered 13999 14000 :=
  one (certified_pair (j:=13999) (d:=321) p3136223681 p3136224323 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p3136671869 : Nat.Prime 3136671869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 3), (353, 1), (1669, 1)]) (.cons p2 (.cons p11 (.cons p353 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p192931 : Nat.Prime 192931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p109 .nil))))) (by decide +kernel)
private theorem p3136672199 : Nat.Prime 3136672199 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (739, 1), (192931, 1)]) (.cons p2 (.cons p11 (.cons p739 (.cons p192931 .nil)))) (by decide +kernel)
private theorem row14000 : Covered 14000 14001 :=
  one (certified_pair (j:=14000) (d:=165) p3136671869 p3136672199 (by decide +kernel))
private theorem p1618741 : Nat.Prime 1618741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p3137120059 : Nat.Prime 3137120059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (1618741, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p1618741 .nil))))) (by decide +kernel)
private theorem p180793 : Nat.Prime 180793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 6), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p3137120137 : Nat.Prime 3137120137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (241, 1), (180793, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p180793 .nil)))) (by decide +kernel)
private theorem row14001 : Covered 14001 14002 :=
  one (certified_pair (j:=14001) (d:=39) p3137120059 p3137120137 (by decide +kernel))
private theorem p212227 : Nat.Prime 212227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p163 .nil))))) (by decide +kernel)
private theorem p848909 : Nat.Prime 848909 :=
  certified_prime (a:=2) (f:=[(2, 2), (212227, 1)]) (.cons p2 (.cons p212227 .nil)) (by decide +kernel)
private theorem p142616713 : Nat.Prime 142616713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (848909, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p848909 .nil)))) (by decide +kernel)
private theorem p3137567687 : Nat.Prime 3137567687 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (142616713, 1)]) (.cons p2 (.cons p11 (.cons p142616713 .nil))) (by decide +kernel)
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p3137568701 : Nat.Prime 3137568701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (661, 1), (6781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p661 (.cons p6781 .nil))))) (by decide +kernel)
private theorem row14002 : Covered 14002 14003 :=
  one (certified_pair (j:=14002) (d:=507) p3137567687 p3137568701 (by decide +kernel))
private theorem p23827 : Nat.Prime 23827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p313801591 : Nat.Prime 313801591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (439, 1), (23827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 (.cons p23827 .nil))))) (by decide +kernel)
private theorem p3138015911 : Nat.Prime 3138015911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (313801591, 1)]) (.cons p2 (.cons p5 (.cons p313801591 .nil))) (by decide +kernel)
private theorem p24181 : Nat.Prime 24181 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p32443 : Nat.Prime 32443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5407, 1)]) (.cons p2 (.cons p3 (.cons p5407 .nil))) (by decide +kernel)
private theorem p3138016733 : Nat.Prime 3138016733 :=
  certified_prime (a:=2) (f:=[(2, 2), (24181, 1), (32443, 1)]) (.cons p2 (.cons p24181 (.cons p32443 .nil))) (by decide +kernel)
private theorem row14003 : Covered 14003 14004 :=
  one (certified_pair (j:=14003) (d:=411) p3138015911 p3138016733 (by decide +kernel))
private theorem p4023671 : Nat.Prime 4023671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (1223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p8047343 : Nat.Prime 8047343 :=
  certified_prime (a:=5) (f:=[(2, 1), (4023671, 1)]) (.cons p2 (.cons p4023671 .nil)) (by decide +kernel)
private theorem p3138463771 : Nat.Prime 3138463771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (8047343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p8047343 .nil))))) (by decide +kernel)
private theorem p67651 : Nat.Prime 67651 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p3138465193 : Nat.Prime 3138465193 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1933, 1), (67651, 1)]) (.cons p2 (.cons p3 (.cons p1933 (.cons p67651 .nil)))) (by decide +kernel)
private theorem row14004 : Covered 14004 14005 :=
  one (certified_pair (j:=14004) (d:=711) p3138463771 p3138465193 (by decide +kernel))
private theorem p16520593 : Nat.Prime 16520593 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (67, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p467 .nil))))) (by decide +kernel)
private theorem p3138912671 : Nat.Prime 3138912671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (16520593, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p16520593 .nil)))) (by decide +kernel)
private theorem p3138912677 : Nat.Prime 3138912677 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 2), (257, 2)]) (.cons p2 (.cons p109 (.cons p257 .nil))) (by decide +kernel)
private theorem row14005 : Covered 14005 14006 :=
  one (certified_pair (j:=14005) (d:=3) p3138912671 p3138912677 (by decide +kernel))
private theorem p48163 : Nat.Prime 48163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p349 .nil)))) (by decide +kernel)
private theorem p3139360667 : Nat.Prime 3139360667 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (109, 1), (48163, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p109 (.cons p48163 .nil))))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9199 : Nat.Prime 9199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3139361129 : Nat.Prime 3139361129 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (1471, 1), (9199, 1)]) (.cons p2 (.cons p29 (.cons p1471 (.cons p9199 .nil)))) (by decide +kernel)
private theorem row14006 : Covered 14006 14007 :=
  one (certified_pair (j:=14006) (d:=231) p3139360667 p3139361129 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p43391 : Nat.Prime 43391 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (4339, 1)]) (.cons p2 (.cons p5 (.cons p4339 .nil))) (by decide +kernel)
private theorem p86783 : Nat.Prime 86783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43391, 1)]) (.cons p2 (.cons p43391 .nil)) (by decide +kernel)
private theorem p3139808941 : Nat.Prime 3139808941 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (67, 1), (86783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p86783 .nil))))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p28627 : Nat.Prime 28627 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p367 .nil)))) (by decide +kernel)
private theorem p523301561 : Nat.Prime 523301561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (457, 1), (28627, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p28627 .nil)))) (by decide +kernel)
private theorem p3139809367 : Nat.Prime 3139809367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (523301561, 1)]) (.cons p2 (.cons p3 (.cons p523301561 .nil))) (by decide +kernel)
private theorem row14007 : Covered 14007 14008 :=
  one (certified_pair (j:=14007) (d:=213) p3139808941 p3139809367 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p3140257343 : Nat.Prime 3140257343 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (4409, 1), (7577, 1)]) (.cons p2 (.cons p47 (.cons p4409 (.cons p7577 .nil)))) (by decide +kernel)
private theorem p20963 : Nat.Prime 20963 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (223, 1)]) (.cons p2 (.cons p47 (.cons p223 .nil))) (by decide +kernel)
private theorem p22430411 : Nat.Prime 22430411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (20963, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p20963 .nil)))) (by decide +kernel)
private theorem p3140257541 : Nat.Prime 3140257541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (22430411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22430411 .nil)))) (by decide +kernel)
private theorem row14008 : Covered 14008 14009 :=
  one (certified_pair (j:=14008) (d:=99) p3140257343 p3140257541 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p36913 : Nat.Prime 36913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p769 .nil))) (by decide +kernel)
private theorem p3140705693 : Nat.Prime 3140705693 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (239, 1), (36913, 1)]) (.cons p2 (.cons p89 (.cons p239 (.cons p36913 .nil)))) (by decide +kernel)
private theorem p3975577 : Nat.Prime 3975577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 2), (37, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3140705831 : Nat.Prime 3140705831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (79, 1), (3975577, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p3975577 .nil)))) (by decide +kernel)
private theorem row14009 : Covered 14009 14010 :=
  one (certified_pair (j:=14009) (d:=69) p3140705693 p3140705831 (by decide +kernel))
private theorem p34981 : Nat.Prime 34981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p3141153877 : Nat.Prime 3141153877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1069, 1), (34981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1069 (.cons p34981 .nil))))) (by decide +kernel)
private theorem p2326781 : Nat.Prime 2326781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (317, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p367 .nil)))) (by decide +kernel)
private theorem p3141154351 : Nat.Prime 3141154351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (2326781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2326781 .nil)))) (by decide +kernel)
private theorem row14010 : Covered 14010 14011 :=
  one (certified_pair (j:=14010) (d:=237) p3141153877 p3141154351 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p95177 : Nat.Prime 95177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11897, 1)]) (.cons p2 (.cons p11897 .nil)) (by decide +kernel)
private theorem p3141602417 : Nat.Prime 3141602417 :=
  certified_prime (a:=3) (f:=[(2, 4), (2063, 1), (95177, 1)]) (.cons p2 (.cons p2063 (.cons p95177 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p14411021 : Nat.Prime 14411021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (43, 1), (1289, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p1289 .nil))))) (by decide +kernel)
private theorem p3141602579 : Nat.Prime 3141602579 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (14411021, 1)]) (.cons p2 (.cons p109 (.cons p14411021 .nil))) (by decide +kernel)
private theorem row14011 : Covered 14011 14012 :=
  one (certified_pair (j:=14011) (d:=81) p3141602417 p3141602579 (by decide +kernel))
private theorem p25057 : Nat.Prime 25057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1152623 : Nat.Prime 1152623 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (25057, 1)]) (.cons p2 (.cons p23 (.cons p25057 .nil))) (by decide +kernel)
private theorem p3142050299 : Nat.Prime 3142050299 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (47, 1), (1152623, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p1152623 .nil)))) (by decide +kernel)
private theorem p20161 : Nat.Prime 20161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3142051529 : Nat.Prime 3142051529 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (23, 1), (20161, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p20161 .nil))))) (by decide +kernel)
private theorem row14012 : Covered 14012 14013 :=
  one (certified_pair (j:=14012) (d:=615) p3142050299 p3142051529 (by decide +kernel))
private theorem p3795289 : Nat.Prime 3795289 :=
  certified_prime (a:=51) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p3142499293 : Nat.Prime 3142499293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (23, 1), (3795289, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3795289 .nil)))) (by decide +kernel)
private theorem p3142499431 : Nat.Prime 3142499431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (47, 1), (109, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p47 (.cons p109 (.cons p127 .nil)))))))) (by decide +kernel)
private theorem row14013 : Covered 14013 14014 :=
  one (certified_pair (j:=14013) (d:=69) p3142499293 p3142499431 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p3142947683 : Nat.Prime 3142947683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1), (431, 1), (3119, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p431 (.cons p3119 .nil))))) (by decide +kernel)
private theorem p785737 : Nat.Prime 785737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p3142948001 : Nat.Prime 3142948001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (785737, 1)]) (.cons p2 (.cons p5 (.cons p785737 .nil))) (by decide +kernel)
private theorem row14014 : Covered 14014 14015 :=
  one (certified_pair (j:=14014) (d:=159) p3142947683 p3142948001 (by decide +kernel))
private theorem p2857633 : Nat.Prime 2857633 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (17, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 .nil)))) (by decide +kernel)
private theorem p62867927 : Nat.Prime 62867927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2857633, 1)]) (.cons p2 (.cons p11 (.cons p2857633 .nil))) (by decide +kernel)
private theorem p3143396351 : Nat.Prime 3143396351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (62867927, 1)]) (.cons p2 (.cons p5 (.cons p62867927 .nil))) (by decide +kernel)
private theorem p3143396357 : Nat.Prime 3143396357 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 4), (97, 2)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem row14015 : Covered 14015 14016 :=
  one (certified_pair (j:=14015) (d:=3) p3143396351 p3143396357 (by decide +kernel))
private theorem p34613 : Nat.Prime 34613 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (509, 1)]) (.cons p2 (.cons p17 (.cons p509 .nil))) (by decide +kernel)
private theorem p207679 : Nat.Prime 207679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (34613, 1)]) (.cons p2 (.cons p3 (.cons p34613 .nil))) (by decide +kernel)
private theorem p3143844703 : Nat.Prime 3143844703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 2), (207679, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p207679 .nil)))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p139429 : Nat.Prime 139429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1291, 1)]) (.cons p2 (.cons p3 (.cons p1291 .nil))) (by decide +kernel)
private theorem p3143845093 : Nat.Prime 3143845093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1879, 1), (139429, 1)]) (.cons p2 (.cons p3 (.cons p1879 (.cons p139429 .nil)))) (by decide +kernel)
private theorem row14016 : Covered 14016 14017 :=
  one (certified_pair (j:=14016) (d:=195) p3143844703 p3143845093 (by decide +kernel))
private theorem p3144293441 : Nat.Prime 3144293441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (107, 1), (131, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p131 (.cons p701 .nil))))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p122099 : Nat.Prime 122099 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (1489, 1)]) (.cons p2 (.cons p41 (.cons p1489 .nil))) (by decide +kernel)
private theorem p54211957 : Nat.Prime 54211957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (122099, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p122099 .nil)))) (by decide +kernel)
private theorem p3144293507 : Nat.Prime 3144293507 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (54211957, 1)]) (.cons p2 (.cons p29 (.cons p54211957 .nil))) (by decide +kernel)
private theorem row14017 : Covered 14017 14018 :=
  one (certified_pair (j:=14017) (d:=33) p3144293441 p3144293507 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p18944227 : Nat.Prime 18944227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (23, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p2179 .nil))))) (by decide +kernel)
private theorem p3144741683 : Nat.Prime 3144741683 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (18944227, 1)]) (.cons p2 (.cons p83 (.cons p18944227 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p3144742481 : Nat.Prime 3144742481 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1), (59, 1), (1637, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p59 (.cons p1637 .nil)))))) (by decide +kernel)
private theorem row14018 : Covered 14018 14019 :=
  one (certified_pair (j:=14018) (d:=399) p3144741683 p3144742481 (by decide +kernel))
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p104839687 : Nat.Prime 104839687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (89, 1), (9349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p9349 .nil))))) (by decide +kernel)
private theorem p3145190611 : Nat.Prime 3145190611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (104839687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p104839687 .nil)))) (by decide +kernel)
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p445747 : Nat.Prime 445747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (10613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10613 .nil)))) (by decide +kernel)
private theorem p3145190833 : Nat.Prime 3145190833 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (7, 2), (445747, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p445747 .nil)))) (by decide +kernel)
private theorem row14019 : Covered 14019 14020 :=
  one (certified_pair (j:=14019) (d:=111) p3145190611 p3145190833 (by decide +kernel))
private theorem p42508637 : Nat.Prime 42508637 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (79, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p79 (.cons p193 .nil))))) (by decide +kernel)
private theorem p3145639139 : Nat.Prime 3145639139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (42508637, 1)]) (.cons p2 (.cons p37 (.cons p42508637 .nil))) (by decide +kernel)
private theorem p13477 : Nat.Prime 13477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p1123 .nil))) (by decide +kernel)
private theorem p98301239 : Nat.Prime 98301239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (521, 1), (13477, 1)]) (.cons p2 (.cons p7 (.cons p521 (.cons p13477 .nil)))) (by decide +kernel)
private theorem p3145639649 : Nat.Prime 3145639649 :=
  certified_prime (a:=3) (f:=[(2, 5), (98301239, 1)]) (.cons p2 (.cons p98301239 .nil)) (by decide +kernel)
private theorem row14020 : Covered 14020 14021 :=
  one (certified_pair (j:=14020) (d:=255) p3145639139 p3145639649 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p3146087933 : Nat.Prime 3146087933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (41, 1), (61, 1), (1423, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p41 (.cons p61 (.cons p1423 .nil)))))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p548099 : Nat.Prime 548099 :=
  certified_prime (a:=2) (f:=[(2, 1), (179, 1), (1531, 1)]) (.cons p2 (.cons p179 (.cons p1531 .nil))) (by decide +kernel)
private theorem p1573044131 : Nat.Prime 1573044131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (548099, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p548099 .nil))))) (by decide +kernel)
private theorem p3146088263 : Nat.Prime 3146088263 :=
  certified_prime (a:=5) (f:=[(2, 1), (1573044131, 1)]) (.cons p2 (.cons p1573044131 .nil)) (by decide +kernel)
private theorem row14021 : Covered 14021 14022 :=
  one (certified_pair (j:=14021) (d:=165) p3146087933 p3146088263 (by decide +kernel))
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p3146536201 : Nat.Prime 3146536201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (509, 1), (10303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 (.cons p10303 .nil))))) (by decide +kernel)
private theorem p45263 : Nat.Prime 45263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p90527 : Nat.Prime 90527 :=
  certified_prime (a:=5) (f:=[(2, 1), (45263, 1)]) (.cons p2 (.cons p45263 .nil)) (by decide +kernel)
private theorem p3146537467 : Nat.Prime 3146537467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1931, 1), (90527, 1)]) (.cons p2 (.cons p3 (.cons p1931 (.cons p90527 .nil)))) (by decide +kernel)
private theorem row14022 : Covered 14022 14023 :=
  one (certified_pair (j:=14022) (d:=633) p3146536201 p3146537467 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p5619617 : Nat.Prime 5619617 :=
  certified_prime (a:=3) (f:=[(2, 5), (151, 1), (1163, 1)]) (.cons p2 (.cons p151 (.cons p1163 .nil))) (by decide +kernel)
private theorem p3146985521 : Nat.Prime 3146985521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (5619617, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5619617 .nil)))) (by decide +kernel)
private theorem p29989 : Nat.Prime 29989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3146985683 : Nat.Prime 3146985683 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (739, 1), (29989, 1)]) (.cons p2 (.cons p71 (.cons p739 (.cons p29989 .nil)))) (by decide +kernel)
private theorem row14023 : Covered 14023 14024 :=
  one (certified_pair (j:=14023) (d:=81) p3146985521 p3146985683 (by decide +kernel))
private theorem p1237199 : Nat.Prime 1237199 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (83, 1), (257, 1)]) (.cons p2 (.cons p29 (.cons p83 (.cons p257 .nil)))) (by decide +kernel)
private theorem p29692777 : Nat.Prime 29692777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1237199, 1)]) (.cons p2 (.cons p3 (.cons p1237199 .nil))) (by decide +kernel)
private theorem p3147434363 : Nat.Prime 3147434363 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (29692777, 1)]) (.cons p2 (.cons p53 (.cons p29692777 .nil))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p7013 : Nat.Prime 7013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1753, 1)]) (.cons p2 (.cons p1753 .nil)) (by decide +kernel)
private theorem p78685861 : Nat.Prime 78685861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (17, 1), (7013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p7013 .nil)))))) (by decide +kernel)
private theorem p3147434441 : Nat.Prime 3147434441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (78685861, 1)]) (.cons p2 (.cons p5 (.cons p78685861 .nil))) (by decide +kernel)
private theorem row14024 : Covered 14024 14025 :=
  one (certified_pair (j:=14024) (d:=39) p3147434363 p3147434441 (by decide +kernel))
private theorem p1894033 : Nat.Prime 1894033 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (7, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p3147882847 : Nat.Prime 3147882847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1), (1894033, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p1894033 .nil)))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3147883621 : Nat.Prime 3147883621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1567, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1567 (.cons p4783 .nil)))))) (by decide +kernel)
private theorem row14025 : Covered 14025 14026 :=
  one (certified_pair (j:=14025) (d:=387) p3147882847 p3147883621 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1260341 : Nat.Prime 1260341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p3148331819 : Nat.Prime 3148331819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1249, 1), (1260341, 1)]) (.cons p2 (.cons p1249 (.cons p1260341 .nil))) (by decide +kernel)
private theorem p17203 : Nat.Prime 17203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p61 .nil)))) (by decide +kernel)
private theorem p68813 : Nat.Prime 68813 :=
  certified_prime (a:=2) (f:=[(2, 2), (17203, 1)]) (.cons p2 (.cons p17203 .nil)) (by decide +kernel)
private theorem p3148332377 : Nat.Prime 3148332377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (43, 1), (68813, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 (.cons p68813 .nil))))) (by decide +kernel)
private theorem row14026 : Covered 14026 14027 :=
  one (certified_pair (j:=14026) (d:=279) p3148331819 p3148332377 (by decide +kernel))
private theorem p884489 : Nat.Prime 884489 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (23, 2)]) (.cons p2 (.cons p11 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3148780841 : Nat.Prime 3148780841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (89, 1), (884489, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p884489 .nil)))) (by decide +kernel)
private theorem p112456469 : Nat.Prime 112456469 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (37, 1), (127, 1), (193, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p127 (.cons p193 .nil))))) (by decide +kernel)
private theorem p224912939 : Nat.Prime 224912939 :=
  certified_prime (a:=2) (f:=[(2, 1), (112456469, 1)]) (.cons p2 (.cons p112456469 .nil)) (by decide +kernel)
private theorem p3148781147 : Nat.Prime 3148781147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (224912939, 1)]) (.cons p2 (.cons p7 (.cons p224912939 .nil))) (by decide +kernel)
private theorem row14027 : Covered 14027 14028 :=
  one (certified_pair (j:=14027) (d:=153) p3148780841 p3148781147 (by decide +kernel))
private theorem p59509 : Nat.Prime 59509 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p238037 : Nat.Prime 238037 :=
  certified_prime (a:=2) (f:=[(2, 2), (59509, 1)]) (.cons p2 (.cons p59509 .nil)) (by decide +kernel)
private theorem p3149229511 : Nat.Prime 3149229511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 2), (238037, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p238037 .nil))))) (by decide +kernel)
private theorem p28439 : Nat.Prime 28439 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 1), (241, 1)]) (.cons p2 (.cons p59 (.cons p241 .nil))) (by decide +kernel)
private theorem p341269 : Nat.Prime 341269 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (28439, 1)]) (.cons p2 (.cons p3 (.cons p28439 .nil))) (by decide +kernel)
private theorem p3149230333 : Nat.Prime 3149230333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (769, 1), (341269, 1)]) (.cons p2 (.cons p3 (.cons p769 (.cons p341269 .nil)))) (by decide +kernel)
private theorem row14028 : Covered 14028 14029 :=
  one (certified_pair (j:=14028) (d:=411) p3149229511 p3149230333 (by decide +kernel))
private theorem p30137 : Nat.Prime 30137 :=
  certified_prime (a:=3) (f:=[(2, 3), (3767, 1)]) (.cons p2 (.cons p3767 .nil)) (by decide +kernel)
private theorem p34235633 : Nat.Prime 34235633 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (30137, 1)]) (.cons p2 (.cons p71 (.cons p30137 .nil))) (by decide +kernel)
private theorem p3149678237 : Nat.Prime 3149678237 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (34235633, 1)]) (.cons p2 (.cons p23 (.cons p34235633 .nil))) (by decide +kernel)
private theorem p683821 : Nat.Prime 683821 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p131 .nil))))) (by decide +kernel)
private theorem p3149679527 : Nat.Prime 3149679527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (47, 1), (683821, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p683821 .nil)))) (by decide +kernel)
private theorem row14029 : Covered 14029 14030 :=
  one (certified_pair (j:=14029) (d:=645) p3149678237 p3149679527 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p158489 : Nat.Prime 158489 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1801, 1)]) (.cons p2 (.cons p11 (.cons p1801 .nil))) (by decide +kernel)
private theorem p1575063683 : Nat.Prime 1575063683 :=
  certified_prime (a:=2) (f:=[(2, 1), (4969, 1), (158489, 1)]) (.cons p2 (.cons p4969 (.cons p158489 .nil))) (by decide +kernel)
private theorem p3150127367 : Nat.Prime 3150127367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1575063683, 1)]) (.cons p2 (.cons p1575063683 .nil)) (by decide +kernel)
private theorem p181459 : Nat.Prime 181459 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (17, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p593 .nil)))) (by decide +kernel)
private theorem p22500917 : Nat.Prime 22500917 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (181459, 1)]) (.cons p2 (.cons p31 (.cons p181459 .nil))) (by decide +kernel)
private theorem p3150128381 : Nat.Prime 3150128381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (22500917, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22500917 .nil)))) (by decide +kernel)
private theorem row14030 : Covered 14030 14031 :=
  one (certified_pair (j:=14030) (d:=507) p3150127367 p3150128381 (by decide +kernel))
private theorem p64667 : Nat.Prime 64667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p149 .nil)))) (by decide +kernel)
private theorem p9053381 : Nat.Prime 9053381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (64667, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p64667 .nil)))) (by decide +kernel)
private theorem p18106763 : Nat.Prime 18106763 :=
  certified_prime (a:=2) (f:=[(2, 1), (9053381, 1)]) (.cons p2 (.cons p9053381 .nil)) (by decide +kernel)
private theorem p3150576763 : Nat.Prime 3150576763 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (18106763, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p18106763 .nil)))) (by decide +kernel)
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p649871 : Nat.Prime 649871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (4999, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p1299743 : Nat.Prime 1299743 :=
  certified_prime (a:=5) (f:=[(2, 1), (649871, 1)]) (.cons p2 (.cons p649871 .nil)) (by decide +kernel)
private theorem p3150577033 : Nat.Prime 3150577033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (101, 1), (1299743, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1299743 .nil)))) (by decide +kernel)
private theorem row14031 : Covered 14031 14032 :=
  one (certified_pair (j:=14031) (d:=135) p3150576763 p3150577033 (by decide +kernel))
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p45061 : Nat.Prime 45061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p751 .nil)))) (by decide +kernel)
private theorem p3151025609 : Nat.Prime 3151025609 :=
  certified_prime (a:=3) (f:=[(2, 3), (8741, 1), (45061, 1)]) (.cons p2 (.cons p8741 (.cons p45061 .nil))) (by decide +kernel)
private theorem p21997 : Nat.Prime 21997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p112536653 : Nat.Prime 112536653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1279, 1), (21997, 1)]) (.cons p2 (.cons p1279 (.cons p21997 .nil))) (by decide +kernel)
private theorem p225073307 : Nat.Prime 225073307 :=
  certified_prime (a:=2) (f:=[(2, 1), (112536653, 1)]) (.cons p2 (.cons p112536653 .nil)) (by decide +kernel)
private theorem p3151026299 : Nat.Prime 3151026299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (225073307, 1)]) (.cons p2 (.cons p7 (.cons p225073307 .nil))) (by decide +kernel)
private theorem row14032 : Covered 14032 14033 :=
  one (certified_pair (j:=14032) (d:=345) p3151025609 p3151026299 (by decide +kernel))
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p146213 : Nat.Prime 146213 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (3323, 1)]) (.cons p2 (.cons p11 (.cons p3323 .nil))) (by decide +kernel)
private theorem p3151475003 : Nat.Prime 3151475003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (829, 1), (146213, 1)]) (.cons p2 (.cons p13 (.cons p829 (.cons p146213 .nil)))) (by decide +kernel)
private theorem p53633 : Nat.Prime 53633 :=
  certified_prime (a:=3) (f:=[(2, 7), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p3151475081 : Nat.Prime 3151475081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (113, 1), (53633, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p113 (.cons p53633 .nil))))) (by decide +kernel)
private theorem row14033 : Covered 14033 14034 :=
  one (certified_pair (j:=14033) (d:=39) p3151475003 p3151475081 (by decide +kernel))
private theorem p2489671 : Nat.Prime 2489671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (9221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9221 .nil)))) (by decide +kernel)
private theorem p3151923487 : Nat.Prime 3151923487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (211, 1), (2489671, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p2489671 .nil)))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p2550101 : Nat.Prime 2550101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (3643, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3643 .nil)))) (by decide +kernel)
private theorem p3151924837 : Nat.Prime 3151924837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (2550101, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p2550101 .nil)))) (by decide +kernel)
private theorem row14034 : Covered 14034 14035 :=
  one (certified_pair (j:=14034) (d:=675) p3151923487 p3151924837 (by decide +kernel))
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p3152373281 : Nat.Prime 3152373281 :=
  certified_prime (a:=13) (f:=[(2, 5), (5, 1), (7, 1), (401, 1), (7019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p401 (.cons p7019 .nil))))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p2290969 : Nat.Prime 2290969 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (47, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p677 .nil)))) (by decide +kernel)
private theorem p1576186673 : Nat.Prime 1576186673 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (2290969, 1)]) (.cons p2 (.cons p43 (.cons p2290969 .nil))) (by decide +kernel)
private theorem p3152373347 : Nat.Prime 3152373347 :=
  certified_prime (a:=2) (f:=[(2, 1), (1576186673, 1)]) (.cons p2 (.cons p1576186673 .nil)) (by decide +kernel)
private theorem row14035 : Covered 14035 14036 :=
  one (certified_pair (j:=14035) (d:=33) p3152373281 p3152373347 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p122051 : Nat.Prime 122051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (2441, 1)]) (.cons p2 (.cons p5 (.cons p2441 .nil))) (by decide +kernel)
private theorem p3152821433 : Nat.Prime 3152821433 :=
  certified_prime (a:=3) (f:=[(2, 3), (3229, 1), (122051, 1)]) (.cons p2 (.cons p3229 (.cons p122051 .nil))) (by decide +kernel)
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p3152823563 : Nat.Prime 3152823563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (2539, 1), (12671, 1)]) (.cons p2 (.cons p7 (.cons p2539 (.cons p12671 .nil)))) (by decide +kernel)
private theorem row14036 : Covered 14036 14037 :=
  one (certified_pair (j:=14036) (d:=1065) p3152821433 p3152823563 (by decide +kernel))
private theorem p19163 : Nat.Prime 19163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3153271651 : Nat.Prime 3153271651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (1097, 1), (19163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1097 (.cons p19163 .nil))))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p155671 : Nat.Prime 155671 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (5189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5189 .nil)))) (by decide +kernel)
private theorem p3153271777 : Nat.Prime 3153271777 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (211, 1), (155671, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p155671 .nil)))) (by decide +kernel)
private theorem row14037 : Covered 14037 14038 :=
  one (certified_pair (j:=14037) (d:=63) p3153271651 p3153271777 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3153720893 : Nat.Prime 3153720893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (929, 1), (3911, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p929 (.cons p3911 .nil))))) (by decide +kernel)
private theorem p3153721031 : Nat.Prime 3153721031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (269, 1), (797, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p797 (.cons p1471 .nil))))) (by decide +kernel)
private theorem row14038 : Covered 14038 14039 :=
  one (certified_pair (j:=14038) (d:=69) p3153720893 p3153721031 (by decide +kernel))
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3154170083 : Nat.Prime 3154170083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (31, 1), (167, 1), (6217, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p167 (.cons p6217 .nil))))) (by decide +kernel)
private theorem p3154170401 : Nat.Prime 3154170401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (43, 1), (91691, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p91691 .nil)))) (by decide +kernel)
private theorem row14039 : Covered 14039 14040 :=
  one (certified_pair (j:=14039) (d:=159) p3154170083 p3154170401 (by decide +kernel))
private theorem p3154618657 : Nat.Prime 3154618657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (7, 1), (223, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 (.cons p2339 .nil))))) (by decide +kernel)
private theorem p24229 : Nat.Prime 24229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (673, 1)]) (.cons p2 (.cons p3 (.cons p673 .nil))) (by decide +kernel)
private theorem p678413 : Nat.Prime 678413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (24229, 1)]) (.cons p2 (.cons p7 (.cons p24229 .nil))) (by decide +kernel)
private theorem p3154620451 : Nat.Prime 3154620451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (31, 1), (678413, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p678413 .nil))))) (by decide +kernel)
private theorem row14040 : Covered 14040 14041 :=
  one (certified_pair (j:=14040) (d:=897) p3154618657 p3154620451 (by decide +kernel))
private theorem p3314147 : Nat.Prime 3314147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (199, 1), (757, 1)]) (.cons p2 (.cons p11 (.cons p199 (.cons p757 .nil)))) (by decide +kernel)
private theorem p1577533973 : Nat.Prime 1577533973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (3314147, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p3314147 .nil)))) (by decide +kernel)
private theorem p3155067947 : Nat.Prime 3155067947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1577533973, 1)]) (.cons p2 (.cons p1577533973 .nil)) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p114281 : Nat.Prime 114281 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p2857 .nil))) (by decide +kernel)
private theorem p3155069849 : Nat.Prime 3155069849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (29, 1), (114281, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p114281 .nil))))) (by decide +kernel)
private theorem row14041 : Covered 14041 14042 :=
  one (certified_pair (j:=14041) (d:=951) p3155067947 p3155069849 (by decide +kernel))
private theorem p26741677 : Nat.Prime 26741677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (37, 1), (41, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p41 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p3155517887 : Nat.Prime 3155517887 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (26741677, 1)]) (.cons p2 (.cons p59 (.cons p26741677 .nil))) (by decide +kernel)
private theorem p114997 : Nat.Prime 114997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (37, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3219917 : Nat.Prime 3219917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (114997, 1)]) (.cons p2 (.cons p7 (.cons p114997 .nil))) (by decide +kernel)
private theorem p3155518661 : Nat.Prime 3155518661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (3219917, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3219917 .nil)))) (by decide +kernel)
private theorem row14042 : Covered 14042 14043 :=
  one (certified_pair (j:=14042) (d:=387) p3155517887 p3155518661 (by decide +kernel))
private theorem p91957 : Nat.Prime 91957 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (79, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p97 .nil)))) (by decide +kernel)
private theorem p919571 : Nat.Prime 919571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (91957, 1)]) (.cons p2 (.cons p5 (.cons p91957 .nil))) (by decide +kernel)
private theorem p3155967673 : Nat.Prime 3155967673 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (919571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p919571 .nil))))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p38977 : Nat.Prime 38977 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3155967691 : Nat.Prime 3155967691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2699, 1), (38977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2699 (.cons p38977 .nil))))) (by decide +kernel)
private theorem row14043 : Covered 14043 14044 :=
  one (certified_pair (j:=14043) (d:=9) p3155967673 p3155967691 (by decide +kernel))
private theorem p14767 : Nat.Prime 14767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p53437 : Nat.Prime 53437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3156416717 : Nat.Prime 3156416717 :=
  certified_prime (a:=2) (f:=[(2, 2), (14767, 1), (53437, 1)]) (.cons p2 (.cons p14767 (.cons p53437 .nil))) (by decide +kernel)
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p350869 : Nat.Prime 350869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4177, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4177 .nil)))) (by decide +kernel)
private theorem p1578208763 : Nat.Prime 1578208763 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (173, 1), (350869, 1)]) (.cons p2 (.cons p13 (.cons p173 (.cons p350869 .nil)))) (by decide +kernel)
private theorem p3156417527 : Nat.Prime 3156417527 :=
  certified_prime (a:=5) (f:=[(2, 1), (1578208763, 1)]) (.cons p2 (.cons p1578208763 .nil)) (by decide +kernel)
private theorem row14044 : Covered 14044 14045 :=
  one (certified_pair (j:=14044) (d:=405) p3156416717 p3156417527 (by decide +kernel))
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p62401 : Nat.Prime 62401 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3156866591 : Nat.Prime 3156866591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (5059, 1), (62401, 1)]) (.cons p2 (.cons p5 (.cons p5059 (.cons p62401 .nil)))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3156866597 : Nat.Prime 3156866597 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (2161, 2)]) (.cons p2 (.cons p13 (.cons p2161 .nil))) (by decide +kernel)
private theorem row14045 : Covered 14045 14046 :=
  one (certified_pair (j:=14045) (d:=3) p3156866591 p3156866597 (by decide +kernel))
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p142183 : Nat.Prime 142183 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 3), (2633, 1)]) (.cons p2 (.cons p3 (.cons p2633 .nil))) (by decide +kernel)
private theorem p3157315699 : Nat.Prime 3157315699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3701, 1), (142183, 1)]) (.cons p2 (.cons p3 (.cons p3701 (.cons p142183 .nil)))) (by decide +kernel)
private theorem p270689 : Nat.Prime 270689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (769, 1)]) (.cons p2 (.cons p11 (.cons p769 .nil))) (by decide +kernel)
private theorem p3157316497 : Nat.Prime 3157316497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 6), (270689, 1)]) (.cons p2 (.cons p3 (.cons p270689 .nil))) (by decide +kernel)
private theorem row14046 : Covered 14046 14047 :=
  one (certified_pair (j:=14046) (d:=399) p3157315699 p3157316497 (by decide +kernel))
private theorem p16831 : Nat.Prime 16831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p5520569 : Nat.Prime 5520569 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (16831, 1)]) (.cons p2 (.cons p41 (.cons p16831 .nil))) (by decide +kernel)
private theorem p3157765469 : Nat.Prime 3157765469 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (5520569, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p5520569 .nil)))) (by decide +kernel)
private theorem p17681 : Nat.Prime 17681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p318259 : Nat.Prime 318259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17681, 1)]) (.cons p2 (.cons p3 (.cons p17681 .nil))) (by decide +kernel)
private theorem p3157765799 : Nat.Prime 3157765799 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (41, 1), (318259, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p318259 .nil)))) (by decide +kernel)
private theorem row14047 : Covered 14047 14048 :=
  one (certified_pair (j:=14047) (d:=165) p3157765469 p3157765799 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p394481 : Nat.Prime 394481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4931, 1)]) (.cons p2 (.cons p5 (.cons p4931 .nil))) (by decide +kernel)
private theorem p3158214887 : Nat.Prime 3158214887 :=
  certified_prime (a:=5) (f:=[(2, 1), (4003, 1), (394481, 1)]) (.cons p2 (.cons p4003 (.cons p394481 .nil))) (by decide +kernel)
private theorem p108739 : Nat.Prime 108739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p863 .nil)))) (by decide +kernel)
private theorem p3158215517 : Nat.Prime 3158215517 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (137, 1), (108739, 1)]) (.cons p2 (.cons p53 (.cons p137 (.cons p108739 .nil)))) (by decide +kernel)
private theorem row14048 : Covered 14048 14049 :=
  one (certified_pair (j:=14048) (d:=315) p3158214887 p3158215517 (by decide +kernel))
private theorem p31321 : Nat.Prime 31321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p689063 : Nat.Prime 689063 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31321, 1)]) (.cons p2 (.cons p11 (.cons p31321 .nil))) (by decide +kernel)
private theorem p3158664793 : Nat.Prime 3158664793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (191, 1), (689063, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p689063 .nil)))) (by decide +kernel)
private theorem p99611 : Nat.Prime 99611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1423, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p3158664811 : Nat.Prime 3158664811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (151, 1), (99611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p151 (.cons p99611 .nil)))))) (by decide +kernel)
private theorem row14049 : Covered 14049 14050 :=
  one (certified_pair (j:=14049) (d:=9) p3158664793 p3158664811 (by decide +kernel))
private theorem p18583 : Nat.Prime 18583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p743321 : Nat.Prime 743321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (18583, 1)]) (.cons p2 (.cons p5 (.cons p18583 .nil))) (by decide +kernel)
private theorem p3159114251 : Nat.Prime 3159114251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (17, 1), (743321, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p743321 .nil)))) (by decide +kernel)
private theorem p1375921 : Nat.Prime 1375921 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 3), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3159114617 : Nat.Prime 3159114617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (1375921, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p1375921 .nil)))) (by decide +kernel)
private theorem row14050 : Covered 14050 14051 :=
  one (certified_pair (j:=14050) (d:=183) p3159114251 p3159114617 (by decide +kernel))
private theorem p789891007 : Nat.Prime 789891007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (701, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p701 (.cons p2803 .nil))))) (by decide +kernel)
private theorem p3159564029 : Nat.Prime 3159564029 :=
  certified_prime (a:=2) (f:=[(2, 2), (789891007, 1)]) (.cons p2 (.cons p789891007 .nil)) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3159564167 : Nat.Prime 3159564167 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (127, 1), (151, 1), (7489, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p151 (.cons p7489 .nil))))) (by decide +kernel)
private theorem row14051 : Covered 14051 14052 :=
  one (certified_pair (j:=14051) (d:=69) p3159564029 p3159564167 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p3160013611 : Nat.Prime 3160013611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (2269, 1), (3571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2269 (.cons p3571 .nil)))))) (by decide +kernel)
private theorem p12391 : Nat.Prime 12391 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p272603 : Nat.Prime 272603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (12391, 1)]) (.cons p2 (.cons p11 (.cons p12391 .nil))) (by decide +kernel)
private theorem p3160013977 : Nat.Prime 3160013977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1), (272603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p272603 .nil))))) (by decide +kernel)
private theorem row14052 : Covered 14052 14053 :=
  one (certified_pair (j:=14052) (d:=183) p3160013611 p3160013977 (by decide +kernel))
private theorem p678211 : Nat.Prime 678211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p3160463261 : Nat.Prime 3160463261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (233, 1), (678211, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p678211 .nil)))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p126611 : Nat.Prime 126611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p3160463783 : Nat.Prime 3160463783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1783, 1), (126611, 1)]) (.cons p2 (.cons p7 (.cons p1783 (.cons p126611 .nil)))) (by decide +kernel)
private theorem row14053 : Covered 14053 14054 :=
  one (certified_pair (j:=14053) (d:=261) p3160463261 p3160463783 (by decide +kernel))
private theorem p3160913201 : Nat.Prime 3160913201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (59, 1), (151, 1), (887, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p151 (.cons p887 .nil))))) (by decide +kernel)
private theorem p5624401 : Nat.Prime 5624401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (43, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p109 .nil))))) (by decide +kernel)
private theorem p3160913363 : Nat.Prime 3160913363 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1), (5624401, 1)]) (.cons p2 (.cons p281 (.cons p5624401 .nil))) (by decide +kernel)
private theorem row14054 : Covered 14054 14055 :=
  one (certified_pair (j:=14054) (d:=81) p3160913201 p3160913363 (by decide +kernel))
private theorem p5546251 : Nat.Prime 5546251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 4), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p3161363071 : Nat.Prime 3161363071 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (5546251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p5546251 .nil))))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p3161363077 : Nat.Prime 3161363077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (9371, 2)]) (.cons p2 (.cons p3 (.cons p9371 .nil))) (by decide +kernel)
private theorem row14055 : Covered 14055 14056 :=
  one (certified_pair (j:=14055) (d:=3) p3161363071 p3161363077 (by decide +kernel))
private theorem p790453117 : Nat.Prime 790453117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (193, 1), (3923, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p193 (.cons p3923 .nil))))) (by decide +kernel)
private theorem p3161812469 : Nat.Prime 3161812469 :=
  certified_prime (a:=2) (f:=[(2, 2), (790453117, 1)]) (.cons p2 (.cons p790453117 .nil)) (by decide +kernel)
private theorem p443701 : Nat.Prime 443701 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p3161813327 : Nat.Prime 3161813327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1), (443701, 1)]) (.cons p2 (.cons p7 (.cons p509 (.cons p443701 .nil)))) (by decide +kernel)
private theorem row14056 : Covered 14056 14057 :=
  one (certified_pair (j:=14056) (d:=429) p3161812469 p3161813327 (by decide +kernel))
private theorem p5414833 : Nat.Prime 5414833 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (31, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p21659333 : Nat.Prime 21659333 :=
  certified_prime (a:=2) (f:=[(2, 2), (5414833, 1)]) (.cons p2 (.cons p5414833 .nil)) (by decide +kernel)
private theorem p3162262619 : Nat.Prime 3162262619 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (21659333, 1)]) (.cons p2 (.cons p73 (.cons p21659333 .nil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p23251933 : Nat.Prime 23251933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (71, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p827 .nil))))) (by decide +kernel)
private theorem p3162262889 : Nat.Prime 3162262889 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (23251933, 1)]) (.cons p2 (.cons p17 (.cons p23251933 .nil))) (by decide +kernel)
private theorem row14057 : Covered 14057 14058 :=
  one (certified_pair (j:=14057) (d:=135) p3162262619 p3162262889 (by decide +kernel))
private theorem p11047 : Nat.Prime 11047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p6672389 : Nat.Prime 6672389 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (11047, 1)]) (.cons p2 (.cons p151 (.cons p11047 .nil))) (by decide +kernel)
private theorem p3162712387 : Nat.Prime 3162712387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (6672389, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p6672389 .nil)))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p3162712897 : Nat.Prime 3162712897 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (7, 1), (449, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 (.cons p1747 .nil))))) (by decide +kernel)
private theorem row14058 : Covered 14058 14059 :=
  one (certified_pair (j:=14058) (d:=255) p3162712387 p3162712897 (by decide +kernel))
private theorem p16811 : Nat.Prime 16811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p806929 : Nat.Prime 806929 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (16811, 1)]) (.cons p2 (.cons p3 (.cons p16811 .nil))) (by decide +kernel)
private theorem p8069291 : Nat.Prime 8069291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (806929, 1)]) (.cons p2 (.cons p5 (.cons p806929 .nil))) (by decide +kernel)
private theorem p3163162073 : Nat.Prime 3163162073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (8069291, 1)]) (.cons p2 (.cons p7 (.cons p8069291 .nil))) (by decide +kernel)
private theorem p43331 : Nat.Prime 43331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p619 .nil)))) (by decide +kernel)
private theorem p63263261 : Nat.Prime 63263261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (43331, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p43331 .nil)))) (by decide +kernel)
private theorem p3163163051 : Nat.Prime 3163163051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (63263261, 1)]) (.cons p2 (.cons p5 (.cons p63263261 .nil))) (by decide +kernel)
private theorem row14059 : Covered 14059 14060 :=
  one (certified_pair (j:=14059) (d:=489) p3163162073 p3163163051 (by decide +kernel))
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p92693 : Nat.Prime 92693 :=
  certified_prime (a:=2) (f:=[(2, 2), (23173, 1)]) (.cons p2 (.cons p23173 .nil)) (by decide +kernel)
private theorem p3163612091 : Nat.Prime 3163612091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3413, 1), (92693, 1)]) (.cons p2 (.cons p5 (.cons p3413 (.cons p92693 .nil)))) (by decide +kernel)
private theorem p19709 : Nat.Prime 19709 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (379, 1)]) (.cons p2 (.cons p13 (.cons p379 .nil))) (by decide +kernel)
private theorem p39419 : Nat.Prime 39419 :=
  certified_prime (a:=2) (f:=[(2, 1), (19709, 1)]) (.cons p2 (.cons p19709 .nil)) (by decide +kernel)
private theorem p1892113 : Nat.Prime 1892113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (39419, 1)]) (.cons p2 (.cons p3 (.cons p39419 .nil))) (by decide +kernel)
private theorem p3163612937 : Nat.Prime 3163612937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (1892113, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1892113 .nil)))) (by decide +kernel)
private theorem row14060 : Covered 14060 14061 :=
  one (certified_pair (j:=14060) (d:=423) p3163612091 p3163612937 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p5867 : Nat.Prime 5867 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p419 .nil))) (by decide +kernel)
private theorem p3164061367 : Nat.Prime 3164061367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (3329, 1), (5867, 1)]) (.cons p2 (.cons p3 (.cons p3329 (.cons p5867 .nil)))) (by decide +kernel)
private theorem p23970179 : Nat.Prime 23970179 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (167, 1), (1669, 1)]) (.cons p2 (.cons p43 (.cons p167 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p3164063629 : Nat.Prime 3164063629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23970179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23970179 .nil)))) (by decide +kernel)
private theorem row14061 : Covered 14061 14062 :=
  one (certified_pair (j:=14061) (d:=1131) p3164061367 p3164063629 (by decide +kernel))
private theorem p441971 : Nat.Prime 441971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p229 .nil)))) (by decide +kernel)
private theorem p3164512361 : Nat.Prime 3164512361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (179, 1), (441971, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p441971 .nil)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p581071 : Nat.Prime 581071 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2767 .nil))))) (by decide +kernel)
private theorem p3164512667 : Nat.Prime 3164512667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (389, 1), (581071, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p581071 .nil)))) (by decide +kernel)
private theorem row14062 : Covered 14062 14063 :=
  one (certified_pair (j:=14062) (d:=153) p3164512361 p3164512667 (by decide +kernel))
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p43049 : Nat.Prime 43049 :=
  certified_prime (a:=3) (f:=[(2, 3), (5381, 1)]) (.cons p2 (.cons p5381 .nil)) (by decide +kernel)
private theorem p3164962481 : Nat.Prime 3164962481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (919, 1), (43049, 1)]) (.cons p2 (.cons p5 (.cons p919 (.cons p43049 .nil)))) (by decide +kernel)
private theorem p17780689 : Nat.Prime 17780689 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (79, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p521 .nil)))) (by decide +kernel)
private theorem p3164962643 : Nat.Prime 3164962643 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (17780689, 1)]) (.cons p2 (.cons p89 (.cons p17780689 .nil))) (by decide +kernel)
private theorem row14063 : Covered 14063 14064 :=
  one (certified_pair (j:=14063) (d:=81) p3164962481 p3164962643 (by decide +kernel))
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p79621 : Nat.Prime 79621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p3165412477 : Nat.Prime 3165412477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3313, 1), (79621, 1)]) (.cons p2 (.cons p3 (.cons p3313 (.cons p79621 .nil)))) (by decide +kernel)
private theorem p66587 : Nat.Prime 66587 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (197, 1)]) (.cons p2 (.cons p13 (.cons p197 .nil))) (by decide +kernel)
private theorem p3165412807 : Nat.Prime 3165412807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (139, 1), (66587, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p139 (.cons p66587 .nil))))) (by decide +kernel)
private theorem row14064 : Covered 14064 14065 :=
  one (certified_pair (j:=14064) (d:=165) p3165412477 p3165412807 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p19304039 : Nat.Prime 19304039 :=
  certified_prime (a:=17) (f:=[(2, 1), (13, 1), (19, 1), (23, 1), (1699, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p23 (.cons p1699 .nil))))) (by decide +kernel)
private theorem p3165862397 : Nat.Prime 3165862397 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (19304039, 1)]) (.cons p2 (.cons p41 (.cons p19304039 .nil))) (by decide +kernel)
private theorem p11981 : Nat.Prime 11981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p599 .nil))) (by decide +kernel)
private theorem p862633 : Nat.Prime 862633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11981, 1)]) (.cons p2 (.cons p3 (.cons p11981 .nil))) (by decide +kernel)
private theorem p3165863111 : Nat.Prime 3165863111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1), (862633, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p862633 .nil)))) (by decide +kernel)
private theorem row14065 : Covered 14065 14066 :=
  one (certified_pair (j:=14065) (d:=357) p3165862397 p3165863111 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p14543 : Nat.Prime 14543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p661 .nil))) (by decide +kernel)
private theorem p290861 : Nat.Prime 290861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (14543, 1)]) (.cons p2 (.cons p5 (.cons p14543 .nil))) (by decide +kernel)
private theorem p3166312847 : Nat.Prime 3166312847 :=
  certified_prime (a:=5) (f:=[(2, 1), (5443, 1), (290861, 1)]) (.cons p2 (.cons p5443 (.cons p290861 .nil))) (by decide +kernel)
private theorem p3166312949 : Nat.Prime 3166312949 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (1021, 1), (3217, 1)]) (.cons p2 (.cons p241 (.cons p1021 (.cons p3217 .nil)))) (by decide +kernel)
private theorem row14066 : Covered 14066 14067 :=
  one (certified_pair (j:=14066) (d:=51) p3166312847 p3166312949 (by decide +kernel))
private theorem p52779379 : Nat.Prime 52779379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (653, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p653 (.cons p709 .nil))))) (by decide +kernel)
private theorem p3166762741 : Nat.Prime 3166762741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (52779379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p52779379 .nil)))) (by decide +kernel)
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p62483 : Nat.Prime 62483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4463, 1)]) (.cons p2 (.cons p7 (.cons p4463 .nil))) (by decide +kernel)
private theorem p3166763407 : Nat.Prime 3166763407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8447, 1), (62483, 1)]) (.cons p2 (.cons p3 (.cons p8447 (.cons p62483 .nil)))) (by decide +kernel)
private theorem row14067 : Covered 14067 14068 :=
  one (certified_pair (j:=14067) (d:=333) p3166762741 p3166763407 (by decide +kernel))
private theorem p563561 : Nat.Prime 563561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p193 .nil)))) (by decide +kernel)
private theorem p1583606411 : Nat.Prime 1583606411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (281, 1), (563561, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p563561 .nil)))) (by decide +kernel)
private theorem p3167212823 : Nat.Prime 3167212823 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583606411, 1)]) (.cons p2 (.cons p1583606411 .nil)) (by decide +kernel)
private theorem p2083693 : Nat.Prime 2083693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p8334773 : Nat.Prime 8334773 :=
  certified_prime (a:=2) (f:=[(2, 2), (2083693, 1)]) (.cons p2 (.cons p2083693 .nil)) (by decide +kernel)
private theorem p3167213741 : Nat.Prime 3167213741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (8334773, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p8334773 .nil)))) (by decide +kernel)
private theorem row14068 : Covered 14068 14069 :=
  one (certified_pair (j:=14068) (d:=459) p3167212823 p3167213741 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p15473 : Nat.Prime 15473 :=
  certified_prime (a:=3) (f:=[(2, 4), (967, 1)]) (.cons p2 (.cons p967 .nil)) (by decide +kernel)
private theorem p3167663507 : Nat.Prime 3167663507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (2089, 1), (15473, 1)]) (.cons p2 (.cons p7 (.cons p2089 (.cons p15473 .nil)))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3167663537 : Nat.Prime 3167663537 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (1783, 1), (3001, 1)]) (.cons p2 (.cons p37 (.cons p1783 (.cons p3001 .nil)))) (by decide +kernel)
private theorem row14069 : Covered 14069 14070 :=
  one (certified_pair (j:=14069) (d:=15) p3167663507 p3167663537 (by decide +kernel))
private theorem p89057 : Nat.Prime 89057 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p3168113719 : Nat.Prime 3168113719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 2), (89057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p89057 .nil))))) (by decide +kernel)
private theorem p3384737 : Nat.Prime 3384737 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 2), (293, 1)]) (.cons p2 (.cons p19 (.cons p293 .nil))) (by decide +kernel)
private theorem p88003163 : Nat.Prime 88003163 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (3384737, 1)]) (.cons p2 (.cons p13 (.cons p3384737 .nil))) (by decide +kernel)
private theorem p3168113869 : Nat.Prime 3168113869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (88003163, 1)]) (.cons p2 (.cons p3 (.cons p88003163 .nil))) (by decide +kernel)
private theorem row14070 : Covered 14070 14071 :=
  one (certified_pair (j:=14070) (d:=75) p3168113719 p3168113869 (by decide +kernel))
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p41627 : Nat.Prime 41627 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1601, 1)]) (.cons p2 (.cons p13 (.cons p1601 .nil))) (by decide +kernel)
private theorem p3168563987 : Nat.Prime 3168563987 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (5437, 1), (41627, 1)]) (.cons p2 (.cons p7 (.cons p5437 (.cons p41627 .nil)))) (by decide +kernel)
private theorem p35837 : Nat.Prime 35837 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p198035263 : Nat.Prime 198035263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (307, 1), (35837, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p35837 .nil)))) (by decide +kernel)
private theorem p3168564209 : Nat.Prime 3168564209 :=
  certified_prime (a:=3) (f:=[(2, 4), (198035263, 1)]) (.cons p2 (.cons p198035263 .nil)) (by decide +kernel)
private theorem row14071 : Covered 14071 14072 :=
  one (certified_pair (j:=14071) (d:=111) p3168563987 p3168564209 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p17989 : Nat.Prime 17989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p1499 .nil))) (by decide +kernel)
private theorem p44041 : Nat.Prime 44041 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p367 .nil)))) (by decide +kernel)
private theorem p3169014197 : Nat.Prime 3169014197 :=
  certified_prime (a:=2) (f:=[(2, 2), (17989, 1), (44041, 1)]) (.cons p2 (.cons p17989 (.cons p44041 .nil))) (by decide +kernel)
private theorem p41231 : Nat.Prime 41231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p316901467 : Nat.Prime 316901467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (61, 1), (41231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p41231 .nil))))) (by decide +kernel)
private theorem p3169014671 : Nat.Prime 3169014671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (316901467, 1)]) (.cons p2 (.cons p5 (.cons p316901467 .nil))) (by decide +kernel)
private theorem row14072 : Covered 14072 14073 :=
  one (certified_pair (j:=14072) (d:=237) p3169014197 p3169014671 (by decide +kernel))
private theorem p137707 : Nat.Prime 137707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p389 .nil)))) (by decide +kernel)
private theorem p3169464313 : Nat.Prime 3169464313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (137, 1), (137707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p137707 .nil))))) (by decide +kernel)
private theorem p98369 : Nat.Prime 98369 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (53, 1)]) (.cons p2 (.cons p29 (.cons p53 .nil))) (by decide +kernel)
private theorem p196739 : Nat.Prime 196739 :=
  certified_prime (a:=2) (f:=[(2, 1), (98369, 1)]) (.cons p2 (.cons p98369 .nil)) (by decide +kernel)
private theorem p3169465291 : Nat.Prime 3169465291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (179, 1), (196739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p196739 .nil))))) (by decide +kernel)
private theorem row14073 : Covered 14073 14074 :=
  one (certified_pair (j:=14073) (d:=489) p3169464313 p3169465291 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p78697 : Nat.Prime 78697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1093, 1)]) (.cons p2 (.cons p3 (.cons p1093 .nil))) (by decide +kernel)
private theorem p1584957581 : Nat.Prime 1584957581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (53, 1), (78697, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p53 (.cons p78697 .nil))))) (by decide +kernel)
private theorem p3169915163 : Nat.Prime 3169915163 :=
  certified_prime (a:=2) (f:=[(2, 1), (1584957581, 1)]) (.cons p2 (.cons p1584957581 .nil)) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p79247881 : Nat.Prime 79247881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (23, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p563 .nil)))))) (by decide +kernel)
private theorem p3169915241 : Nat.Prime 3169915241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (79247881, 1)]) (.cons p2 (.cons p5 (.cons p79247881 .nil))) (by decide +kernel)
private theorem row14074 : Covered 14074 14075 :=
  one (certified_pair (j:=14074) (d:=39) p3169915163 p3169915241 (by decide +kernel))
private theorem p105503 : Nat.Prime 105503 :=
  certified_prime (a:=10) (f:=[(2, 1), (17, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3170365151 : Nat.Prime 3170365151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (601, 1), (105503, 1)]) (.cons p2 (.cons p5 (.cons p601 (.cons p105503 .nil)))) (by decide +kernel)
private theorem p792591529 : Nat.Prime 792591529 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (199, 1), (263, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p263 (.cons p631 .nil))))) (by decide +kernel)
private theorem p3170366117 : Nat.Prime 3170366117 :=
  certified_prime (a:=2) (f:=[(2, 2), (792591529, 1)]) (.cons p2 (.cons p792591529 .nil)) (by decide +kernel)
private theorem row14075 : Covered 14075 14076 :=
  one (certified_pair (j:=14075) (d:=483) p3170365151 p3170366117 (by decide +kernel))
private theorem p3170815147 : Nat.Prime 3170815147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (17, 1), (223, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p223 (.cons p1721 .nil))))) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p2696273 : Nat.Prime 2696273 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (3919, 1)]) (.cons p2 (.cons p43 (.cons p3919 .nil))) (by decide +kernel)
private theorem p3170817049 : Nat.Prime 3170817049 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (7, 2), (2696273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2696273 .nil)))) (by decide +kernel)
private theorem row14076 : Covered 14076 14077 :=
  one (certified_pair (j:=14076) (d:=951) p3170815147 p3170817049 (by decide +kernel))
private theorem p13829 : Nat.Prime 13829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3457, 1)]) (.cons p2 (.cons p3457 .nil)) (by decide +kernel)
private theorem p16179931 : Nat.Prime 16179931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (13829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p13829 .nil))))) (by decide +kernel)
private theorem p3171266477 : Nat.Prime 3171266477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (16179931, 1)]) (.cons p2 (.cons p7 (.cons p16179931 .nil))) (by decide +kernel)
private theorem p2909419 : Nat.Prime 2909419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (4999, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p3171266711 : Nat.Prime 3171266711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (109, 1), (2909419, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p2909419 .nil)))) (by decide +kernel)
private theorem row14077 : Covered 14077 14078 :=
  one (certified_pair (j:=14077) (d:=117) p3171266477 p3171266711 (by decide +kernel))
private theorem p17620649 : Nat.Prime 17620649 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (227, 1), (313, 1)]) (.cons p2 (.cons p31 (.cons p227 (.cons p313 .nil)))) (by decide +kernel)
private theorem p317171683 : Nat.Prime 317171683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17620649, 1)]) (.cons p2 (.cons p3 (.cons p17620649 .nil))) (by decide +kernel)
private theorem p3171716831 : Nat.Prime 3171716831 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (317171683, 1)]) (.cons p2 (.cons p5 (.cons p317171683 .nil))) (by decide +kernel)
private theorem p1142549 : Nat.Prime 1142549 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (1129, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p2285099 : Nat.Prime 2285099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1142549, 1)]) (.cons p2 (.cons p1142549 .nil)) (by decide +kernel)
private theorem p3171717413 : Nat.Prime 3171717413 :=
  certified_prime (a:=2) (f:=[(2, 2), (347, 1), (2285099, 1)]) (.cons p2 (.cons p347 (.cons p2285099 .nil))) (by decide +kernel)
private theorem row14078 : Covered 14078 14079 :=
  one (certified_pair (j:=14078) (d:=291) p3171716831 p3171717413 (by decide +kernel))
private theorem p410477 : Nat.Prime 410477 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (491, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p491 .nil)))) (by decide +kernel)
private theorem p3283817 : Nat.Prime 3283817 :=
  certified_prime (a:=3) (f:=[(2, 3), (410477, 1)]) (.cons p2 (.cons p410477 .nil)) (by decide +kernel)
private theorem p3172167223 : Nat.Prime 3172167223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (3283817, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p3283817 .nil))))) (by decide +kernel)
private theorem p485041 : Nat.Prime 485041 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p47 .nil))))) (by decide +kernel)
private theorem p3172168141 : Nat.Prime 3172168141 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (109, 1), (485041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p485041 .nil))))) (by decide +kernel)
private theorem row14079 : Covered 14079 14080 :=
  one (certified_pair (j:=14079) (d:=459) p3172167223 p3172168141 (by decide +kernel))
private theorem p56653897 : Nat.Prime 56653897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (19, 2), (503, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p503 .nil))))) (by decide +kernel)
private theorem p226615589 : Nat.Prime 226615589 :=
  certified_prime (a:=2) (f:=[(2, 2), (56653897, 1)]) (.cons p2 (.cons p56653897 .nil)) (by decide +kernel)
private theorem p3172618247 : Nat.Prime 3172618247 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (226615589, 1)]) (.cons p2 (.cons p7 (.cons p226615589 .nil))) (by decide +kernel)
private theorem p311041 : Nat.Prime 311041 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p31726183 : Nat.Prime 31726183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (311041, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p311041 .nil)))) (by decide +kernel)
private theorem p3172618301 : Nat.Prime 3172618301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (31726183, 1)]) (.cons p2 (.cons p5 (.cons p31726183 .nil))) (by decide +kernel)
private theorem row14080 : Covered 14080 14081 :=
  one (certified_pair (j:=14080) (d:=27) p3172618247 p3172618301 (by decide +kernel))
private theorem p3173068319 : Nat.Prime 3173068319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (101, 1), (811, 1), (2767, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p811 (.cons p2767 .nil))))) (by decide +kernel)
private theorem p197921 : Nat.Prime 197921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (1237, 1)]) (.cons p2 (.cons p5 (.cons p1237 .nil))) (by decide +kernel)
private theorem p793267369 : Nat.Prime 793267369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (167, 1), (197921, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p197921 .nil)))) (by decide +kernel)
private theorem p3173069477 : Nat.Prime 3173069477 :=
  certified_prime (a:=2) (f:=[(2, 2), (793267369, 1)]) (.cons p2 (.cons p793267369 .nil)) (by decide +kernel)
private theorem row14081 : Covered 14081 14082 :=
  one (certified_pair (j:=14081) (d:=579) p3173068319 p3173069477 (by decide +kernel))
private theorem p27791 : Nat.Prime 27791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p397 .nil)))) (by decide +kernel)
private theorem p333493 : Nat.Prime 333493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (27791, 1)]) (.cons p2 (.cons p3 (.cons p27791 .nil))) (by decide +kernel)
private theorem p3173519389 : Nat.Prime 3173519389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (61, 1), (333493, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p333493 .nil))))) (by decide +kernel)
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p18329 : Nat.Prime 18329 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p3173519719 : Nat.Prime 3173519719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (9619, 1), (18329, 1)]) (.cons p2 (.cons p3 (.cons p9619 (.cons p18329 .nil)))) (by decide +kernel)
private theorem row14082 : Covered 14082 14083 :=
  one (certified_pair (j:=14082) (d:=165) p3173519389 p3173519719 (by decide +kernel))
private theorem p844141 : Nat.Prime 844141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p3173970161 : Nat.Prime 3173970161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (844141, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p844141 .nil)))) (by decide +kernel)
private theorem p39674629 : Nat.Prime 39674629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (313, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 (.cons p503 .nil))))) (by decide +kernel)
private theorem p1586985161 : Nat.Prime 1586985161 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (39674629, 1)]) (.cons p2 (.cons p5 (.cons p39674629 .nil))) (by decide +kernel)
private theorem p3173970323 : Nat.Prime 3173970323 :=
  certified_prime (a:=2) (f:=[(2, 1), (1586985161, 1)]) (.cons p2 (.cons p1586985161 .nil)) (by decide +kernel)
private theorem row14083 : Covered 14083 14084 :=
  one (certified_pair (j:=14083) (d:=81) p3173970161 p3173970323 (by decide +kernel))
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1491739 : Nat.Prime 1491739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (4691, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p4691 .nil)))) (by decide +kernel)
private theorem p3174420593 : Nat.Prime 3174420593 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (19, 1), (1491739, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1491739 .nil)))) (by decide +kernel)
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p207343 : Nat.Prime 207343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11519, 1)]) (.cons p2 (.cons p3 (.cons p11519 .nil))) (by decide +kernel)
private theorem p3174421331 : Nat.Prime 3174421331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1531, 1), (207343, 1)]) (.cons p2 (.cons p5 (.cons p1531 (.cons p207343 .nil)))) (by decide +kernel)
private theorem row14084 : Covered 14084 14085 :=
  one (certified_pair (j:=14084) (d:=369) p3174420593 p3174421331 (by decide +kernel))
private theorem p6907 : Nat.Prime 6907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p3174871621 : Nat.Prime 3174871621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (163, 1), (6907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p163 (.cons p6907 .nil)))))) (by decide +kernel)
private theorem p3174871807 : Nat.Prime 3174871807 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (179, 1), (967, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p967 (.cons p1019 .nil))))) (by decide +kernel)
private theorem row14085 : Covered 14085 14086 :=
  one (certified_pair (j:=14085) (d:=93) p3174871621 p3174871807 (by decide +kernel))
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p820921 : Nat.Prime 820921 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (6841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6841 .nil)))) (by decide +kernel)
private theorem p3175322429 : Nat.Prime 3175322429 :=
  certified_prime (a:=2) (f:=[(2, 2), (967, 1), (820921, 1)]) (.cons p2 (.cons p967 (.cons p820921 .nil))) (by decide +kernel)
private theorem p92033 : Nat.Prime 92033 :=
  certified_prime (a:=3) (f:=[(2, 7), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p3175322567 : Nat.Prime 3175322567 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1327, 1), (92033, 1)]) (.cons p2 (.cons p13 (.cons p1327 (.cons p92033 .nil)))) (by decide +kernel)
private theorem row14086 : Covered 14086 14087 :=
  one (certified_pair (j:=14086) (d:=69) p3175322429 p3175322567 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p3175773059 : Nat.Prime 3175773059 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (71, 1), (83, 1), (4567, 1)]) (.cons p2 (.cons p59 (.cons p71 (.cons p83 (.cons p4567 .nil))))) (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p42557 : Nat.Prime 42557 :=
  certified_prime (a:=2) (f:=[(2, 2), (10639, 1)]) (.cons p2 (.cons p10639 .nil)) (by decide +kernel)
private theorem p3175773569 : Nat.Prime 3175773569 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (53, 1), (42557, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p42557 .nil)))) (by decide +kernel)
private theorem row14087 : Covered 14087 14088 :=
  one (certified_pair (j:=14087) (d:=255) p3175773059 p3175773569 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p14307313 : Nat.Prime 14307313 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (127, 1), (2347, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p3176223487 : Nat.Prime 3176223487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (14307313, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p14307313 .nil)))) (by decide +kernel)
private theorem p191801 : Nat.Prime 191801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p11508061 : Nat.Prime 11508061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (191801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191801 .nil)))) (by decide +kernel)
private theorem p3176224837 : Nat.Prime 3176224837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (11508061, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p11508061 .nil)))) (by decide +kernel)
private theorem row14088 : Covered 14088 14089 :=
  one (certified_pair (j:=14088) (d:=675) p3176223487 p3176224837 (by decide +kernel))
private theorem p14753 : Nat.Prime 14753 :=
  certified_prime (a:=3) (f:=[(2, 5), (461, 1)]) (.cons p2 (.cons p461 .nil)) (by decide +kernel)
private theorem p53831 : Nat.Prime 53831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p769 .nil)))) (by decide +kernel)
private theorem p3176674973 : Nat.Prime 3176674973 :=
  certified_prime (a:=2) (f:=[(2, 2), (14753, 1), (53831, 1)]) (.cons p2 (.cons p14753 (.cons p53831 .nil))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p45381073 : Nat.Prime 45381073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (61, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p1409 .nil))))) (by decide +kernel)
private theorem p3176675111 : Nat.Prime 3176675111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (45381073, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p45381073 .nil)))) (by decide +kernel)
private theorem row14089 : Covered 14089 14090 :=
  one (certified_pair (j:=14089) (d:=69) p3176674973 p3176675111 (by decide +kernel))
private theorem p3177125321 : Nat.Prime 3177125321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (107, 1), (673, 1), (1103, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p673 (.cons p1103 .nil))))) (by decide +kernel)
private theorem p77167 : Nat.Prime 77167 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 3), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p463003 : Nat.Prime 463003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (77167, 1)]) (.cons p2 (.cons p3 (.cons p77167 .nil))) (by decide +kernel)
private theorem p3177126587 : Nat.Prime 3177126587 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (73, 1), (463003, 1)]) (.cons p2 (.cons p47 (.cons p73 (.cons p463003 .nil)))) (by decide +kernel)
private theorem row14090 : Covered 14090 14091 :=
  one (certified_pair (j:=14090) (d:=633) p3177125321 p3177126587 (by decide +kernel))
private theorem p38767 : Nat.Prime 38767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p3177575923 : Nat.Prime 3177575923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (719, 1), (38767, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p719 (.cons p38767 .nil))))) (by decide +kernel)
private theorem p3177577873 : Nat.Prime 3177577873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (7, 2), (31, 1), (73, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p73 (.cons p199 .nil)))))) (by decide +kernel)
private theorem row14091 : Covered 14091 14092 :=
  one (certified_pair (j:=14091) (d:=975) p3177575923 p3177577873 (by decide +kernel))
private theorem p41911 : Nat.Prime 41911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p127 .nil))))) (by decide +kernel)
private theorem p17854087 : Nat.Prime 17854087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (71, 1), (41911, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p41911 .nil)))) (by decide +kernel)
private theorem p3178027487 : Nat.Prime 3178027487 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (17854087, 1)]) (.cons p2 (.cons p89 (.cons p17854087 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p2407597 : Nat.Prime 2407597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (313, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p641 .nil)))) (by decide +kernel)
private theorem p14445583 : Nat.Prime 14445583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2407597, 1)]) (.cons p2 (.cons p3 (.cons p2407597 .nil))) (by decide +kernel)
private theorem p3178028261 : Nat.Prime 3178028261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (14445583, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p14445583 .nil)))) (by decide +kernel)
private theorem row14092 : Covered 14092 14093 :=
  one (certified_pair (j:=14092) (d:=387) p3178027487 p3178028261 (by decide +kernel))
private theorem p86711 : Nat.Prime 86711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p3178478417 : Nat.Prime 3178478417 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (79, 1), (86711, 1)]) (.cons p2 (.cons p29 (.cons p79 (.cons p86711 .nil)))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p270601 : Nat.Prime 270601 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p3178479347 : Nat.Prime 3178479347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (839, 1), (270601, 1)]) (.cons p2 (.cons p7 (.cons p839 (.cons p270601 .nil)))) (by decide +kernel)
private theorem row14093 : Covered 14093 14094 :=
  one (certified_pair (j:=14093) (d:=465) p3178478417 p3178479347 (by decide +kernel))
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p44071 : Nat.Prime 44071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem p3178929373 : Nat.Prime 3178929373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6011, 1), (44071, 1)]) (.cons p2 (.cons p3 (.cons p6011 (.cons p44071 .nil)))) (by decide +kernel)
private theorem p328063 : Nat.Prime 328063 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 1), (73, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p107 .nil))))) (by decide +kernel)
private theorem p3178930471 : Nat.Prime 3178930471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (328063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p328063 .nil)))))) (by decide +kernel)
private theorem row14094 : Covered 14094 14095 :=
  one (certified_pair (j:=14094) (d:=549) p3178929373 p3178930471 (by decide +kernel))
private theorem p19471 : Nat.Prime 19471 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p20411 : Nat.Prime 20411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p3179380649 : Nat.Prime 3179380649 :=
  certified_prime (a:=3) (f:=[(2, 3), (19471, 1), (20411, 1)]) (.cons p2 (.cons p19471 (.cons p20411 .nil))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p3179381339 : Nat.Prime 3179381339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (211, 1), (353, 1), (3049, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p353 (.cons p3049 .nil))))) (by decide +kernel)
private theorem row14095 : Covered 14095 14096 :=
  one (certified_pair (j:=14095) (d:=345) p3179380649 p3179381339 (by decide +kernel))
private theorem p12113 : Nat.Prime 12113 :=
  certified_prime (a:=3) (f:=[(2, 4), (757, 1)]) (.cons p2 (.cons p757 .nil)) (by decide +kernel)
private theorem p3179832083 : Nat.Prime 3179832083 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (1103, 1), (12113, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1103 (.cons p12113 .nil))))) (by decide +kernel)
private theorem p63313 : Nat.Prime 63313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p3179832113 : Nat.Prime 3179832113 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (73, 1), (63313, 1)]) (.cons p2 (.cons p43 (.cons p73 (.cons p63313 .nil)))) (by decide +kernel)
private theorem row14096 : Covered 14096 14097 :=
  one (certified_pair (j:=14096) (d:=15) p3179832083 p3179832113 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4344649 : Nat.Prime 4344649 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2351 .nil))))) (by decide +kernel)
private theorem p3180283069 : Nat.Prime 3180283069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (4344649, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p4344649 .nil)))) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p3180283399 : Nat.Prime 3180283399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (17, 1), (73, 1), (5273, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p5273 .nil))))) (by decide +kernel)
private theorem row14097 : Covered 14097 14098 :=
  one (certified_pair (j:=14097) (d:=165) p3180283069 p3180283399 (by decide +kernel))
private theorem p229027 : Nat.Prime 229027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p916109 : Nat.Prime 916109 :=
  certified_prime (a:=2) (f:=[(2, 2), (229027, 1)]) (.cons p2 (.cons p229027 .nil)) (by decide +kernel)
private theorem p1832219 : Nat.Prime 1832219 :=
  certified_prime (a:=2) (f:=[(2, 1), (916109, 1)]) (.cons p2 (.cons p916109 .nil)) (by decide +kernel)
private theorem p3664439 : Nat.Prime 3664439 :=
  certified_prime (a:=7) (f:=[(2, 1), (1832219, 1)]) (.cons p2 (.cons p1832219 .nil)) (by decide +kernel)
private theorem p7328879 : Nat.Prime 7328879 :=
  certified_prime (a:=19) (f:=[(2, 1), (3664439, 1)]) (.cons p2 (.cons p3664439 .nil)) (by decide +kernel)
private theorem p3180733487 : Nat.Prime 3180733487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (7328879, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p7328879 .nil)))) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p12269 : Nat.Prime 12269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3067, 1)]) (.cons p2 (.cons p3067 .nil)) (by decide +kernel)
private theorem p147229 : Nat.Prime 147229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (12269, 1)]) (.cons p2 (.cons p3 (.cons p12269 .nil))) (by decide +kernel)
private theorem p3180735317 : Nat.Prime 3180735317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (491, 1), (147229, 1)]) (.cons p2 (.cons p11 (.cons p491 (.cons p147229 .nil)))) (by decide +kernel)
private theorem row14098 : Covered 14098 14099 :=
  one (certified_pair (j:=14098) (d:=915) p3180733487 p3180735317 (by decide +kernel))
private theorem p90313 : Nat.Prime 90313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3181185113 : Nat.Prime 3181185113 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (37, 1), (90313, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 (.cons p90313 .nil))))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p219847 : Nat.Prime 219847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (3331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3331 .nil)))) (by decide +kernel)
private theorem p3181186091 : Nat.Prime 3181186091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1447, 1), (219847, 1)]) (.cons p2 (.cons p5 (.cons p1447 (.cons p219847 .nil)))) (by decide +kernel)
private theorem row14099 : Covered 14099 14100 :=
  one (certified_pair (j:=14099) (d:=489) p3181185113 p3181186091 (by decide +kernel))
private theorem p2146853 : Nat.Prime 2146853 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1), (757, 1)]) (.cons p2 (.cons p709 (.cons p757 .nil))) (by decide +kernel)
private theorem p3181636147 : Nat.Prime 3181636147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (2146853, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p2146853 .nil))))) (by decide +kernel)
private theorem p4418941 : Nat.Prime 4418941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1567 .nil))))) (by decide +kernel)
private theorem p3181637521 : Nat.Prime 3181637521 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (4418941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4418941 .nil)))) (by decide +kernel)
private theorem row14100 : Covered 14100 14101 :=
  one (certified_pair (j:=14100) (d:=687) p3181636147 p3181637521 (by decide +kernel))
private theorem p12889 : Nat.Prime 12889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p1591043939 : Nat.Prime 1591043939 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (181, 1), (12889, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p181 (.cons p12889 .nil))))) (by decide +kernel)
private theorem p3182087879 : Nat.Prime 3182087879 :=
  certified_prime (a:=11) (f:=[(2, 1), (1591043939, 1)]) (.cons p2 (.cons p1591043939 .nil)) (by decide +kernel)
private theorem p3182088317 : Nat.Prime 3182088317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2309, 1), (31321, 1)]) (.cons p2 (.cons p11 (.cons p2309 (.cons p31321 .nil)))) (by decide +kernel)
private theorem row14101 : Covered 14101 14102 :=
  one (certified_pair (j:=14101) (d:=219) p3182087879 p3182088317 (by decide +kernel))
private theorem p3182539361 : Nat.Prime 3182539361 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (11, 1), (13, 1), (31, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p31 (.cons p641 .nil))))))) (by decide +kernel)
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p144660883 : Nat.Prime 144660883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4721, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p4721 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p3182539427 : Nat.Prime 3182539427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (144660883, 1)]) (.cons p2 (.cons p11 (.cons p144660883 .nil))) (by decide +kernel)
private theorem row14102 : Covered 14102 14103 :=
  one (certified_pair (j:=14102) (d:=33) p3182539361 p3182539427 (by decide +kernel))
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p261587 : Nat.Prime 261587 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (10061, 1)]) (.cons p2 (.cons p13 (.cons p10061 .nil))) (by decide +kernel)
private theorem p88416407 : Nat.Prime 88416407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (261587, 1)]) (.cons p2 (.cons p13 (.cons p261587 .nil))) (by decide +kernel)
private theorem p3182990653 : Nat.Prime 3182990653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (88416407, 1)]) (.cons p2 (.cons p3 (.cons p88416407 .nil))) (by decide +kernel)
private theorem p285983 : Nat.Prime 285983 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (6217, 1)]) (.cons p2 (.cons p23 (.cons p6217 .nil))) (by decide +kernel)
private theorem p3182990791 : Nat.Prime 3182990791 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1), (285983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p285983 .nil)))))) (by decide +kernel)
private theorem row14103 : Covered 14103 14104 :=
  one (certified_pair (j:=14103) (d:=69) p3182990653 p3182990791 (by decide +kernel))
private theorem p20639 : Nat.Prime 20639 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (607, 1)]) (.cons p2 (.cons p17 (.cons p607 .nil))) (by decide +kernel)
private theorem p38561 : Nat.Prime 38561 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p3183441917 : Nat.Prime 3183441917 :=
  certified_prime (a:=2) (f:=[(2, 2), (20639, 1), (38561, 1)]) (.cons p2 (.cons p20639 (.cons p38561 .nil))) (by decide +kernel)
private theorem p57139 : Nat.Prime 57139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3183442247 : Nat.Prime 3183442247 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (313, 1), (57139, 1)]) (.cons p2 (.cons p89 (.cons p313 (.cons p57139 .nil)))) (by decide +kernel)
private theorem row14104 : Covered 14104 14105 :=
  one (certified_pair (j:=14104) (d:=165) p3183441917 p3183442247 (by decide +kernel))
private theorem p30469 : Nat.Prime 30469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p2539 .nil))) (by decide +kernel)
private theorem p731257 : Nat.Prime 731257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (30469, 1)]) (.cons p2 (.cons p3 (.cons p30469 .nil))) (by decide +kernel)
private theorem p3183892979 : Nat.Prime 3183892979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (311, 1), (731257, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p731257 .nil)))) (by decide +kernel)
private theorem p1431607 : Nat.Prime 1431607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (109, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p199 .nil))))) (by decide +kernel)
private theorem p3183893969 : Nat.Prime 3183893969 :=
  certified_prime (a:=3) (f:=[(2, 4), (139, 1), (1431607, 1)]) (.cons p2 (.cons p139 (.cons p1431607 .nil))) (by decide +kernel)
private theorem row14105 : Covered 14105 14106 :=
  one (certified_pair (j:=14105) (d:=495) p3183892979 p3183893969 (by decide +kernel))
private theorem p60821 : Nat.Prime 60821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3041, 1)]) (.cons p2 (.cons p5 (.cons p3041 .nil))) (by decide +kernel)
private theorem p3184344277 : Nat.Prime 3184344277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4363, 1), (60821, 1)]) (.cons p2 (.cons p3 (.cons p4363 (.cons p60821 .nil)))) (by decide +kernel)
private theorem p1674209 : Nat.Prime 1674209 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1), (463, 1)]) (.cons p2 (.cons p113 (.cons p463 .nil))) (by decide +kernel)
private theorem p3184345519 : Nat.Prime 3184345519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (317, 1), (1674209, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p1674209 .nil)))) (by decide +kernel)
private theorem row14106 : Covered 14106 14107 :=
  one (certified_pair (j:=14106) (d:=621) p3184344277 p3184345519 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1522369 : Nat.Prime 1522369 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 3), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p3184795949 : Nat.Prime 3184795949 :=
  certified_prime (a:=3) (f:=[(2, 2), (523, 1), (1522369, 1)]) (.cons p2 (.cons p523 (.cons p1522369 .nil))) (by decide +kernel)
private theorem p586087 : Nat.Prime 586087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p137 .nil))))) (by decide +kernel)
private theorem p3184796759 : Nat.Prime 3184796759 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (586087, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p586087 .nil))))) (by decide +kernel)
private theorem row14107 : Covered 14107 14108 :=
  one (certified_pair (j:=14107) (d:=405) p3184795949 p3184796759 (by decide +kernel))
private theorem p13162181 : Nat.Prime 13162181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (211, 1), (3119, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p3119 .nil)))) (by decide +kernel)
private theorem p3185247803 : Nat.Prime 3185247803 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (13162181, 1)]) (.cons p2 (.cons p11 (.cons p13162181 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p79631197 : Nat.Prime 79631197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (83, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p4703 .nil))))) (by decide +kernel)
private theorem p3185247881 : Nat.Prime 3185247881 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (79631197, 1)]) (.cons p2 (.cons p5 (.cons p79631197 .nil))) (by decide +kernel)
private theorem row14108 : Covered 14108 14109 :=
  one (certified_pair (j:=14108) (d:=39) p3185247803 p3185247881 (by decide +kernel))
private theorem p208379 : Nat.Prime 208379 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (2423, 1)]) (.cons p2 (.cons p43 (.cons p2423 .nil))) (by decide +kernel)
private theorem p2917307 : Nat.Prime 2917307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (208379, 1)]) (.cons p2 (.cons p7 (.cons p208379 .nil))) (by decide +kernel)
private theorem p40842299 : Nat.Prime 40842299 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (2917307, 1)]) (.cons p2 (.cons p7 (.cons p2917307 .nil))) (by decide +kernel)
private theorem p3185699323 : Nat.Prime 3185699323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (40842299, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p40842299 .nil)))) (by decide +kernel)
private theorem p3185699401 : Nat.Prime 3185699401 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 2), (13, 1), (109, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p109 (.cons p1249 .nil)))))) (by decide +kernel)
private theorem row14109 : Covered 14109 14110 :=
  one (certified_pair (j:=14109) (d:=39) p3185699323 p3185699401 (by decide +kernel))
private theorem p18307 : Nat.Prime 18307 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 4), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p3186150281 : Nat.Prime 3186150281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (229, 1), (18307, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p229 (.cons p18307 .nil))))) (by decide +kernel)
private theorem p9773471 : Nat.Prime 9773471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p43 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p3186151547 : Nat.Prime 3186151547 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (9773471, 1)]) (.cons p2 (.cons p163 (.cons p9773471 .nil))) (by decide +kernel)
private theorem row14110 : Covered 14110 14111 :=
  one (certified_pair (j:=14110) (d:=633) p3186150281 p3186151547 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p25698403 : Nat.Prime 25698403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1049, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1049 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p3186601973 : Nat.Prime 3186601973 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (25698403, 1)]) (.cons p2 (.cons p31 (.cons p25698403 .nil))) (by decide +kernel)
private theorem p86297 : Nat.Prime 86297 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3186603023 : Nat.Prime 3186603023 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (499, 1), (86297, 1)]) (.cons p2 (.cons p37 (.cons p499 (.cons p86297 .nil)))) (by decide +kernel)
private theorem row14111 : Covered 14111 14112 :=
  one (certified_pair (j:=14111) (d:=525) p3186601973 p3186603023 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p3187054021 : Nat.Prime 3187054021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (457, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p457 (.cons p2473 .nil)))))) (by decide +kernel)
private theorem p66739 : Nat.Prime 66739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3187054207 : Nat.Prime 3187054207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (379, 1), (66739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 (.cons p66739 .nil))))) (by decide +kernel)
private theorem row14112 : Covered 14112 14113 :=
  one (certified_pair (j:=14112) (d:=93) p3187054021 p3187054207 (by decide +kernel))
private theorem p130411 : Nat.Prime 130411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p3187505663 : Nat.Prime 3187505663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (101, 1), (130411, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p130411 .nil)))) (by decide +kernel)
private theorem p3187505861 : Nat.Prime 3187505861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 3), (11, 1), (53, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p797 .nil)))))) (by decide +kernel)
private theorem row14113 : Covered 14113 14114 :=
  one (certified_pair (j:=14113) (d:=99) p3187505663 p3187505861 (by decide +kernel))
private theorem p23041 : Nat.Prime 23041 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p691231 : Nat.Prime 691231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23041 .nil)))) (by decide +kernel)
private theorem p3187957373 : Nat.Prime 3187957373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1153, 1), (691231, 1)]) (.cons p2 (.cons p1153 (.cons p691231 .nil))) (by decide +kernel)
private theorem p4490081 : Nat.Prime 4490081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (19, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p211 .nil))))) (by decide +kernel)
private theorem p3187957511 : Nat.Prime 3187957511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (71, 1), (4490081, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p4490081 .nil)))) (by decide +kernel)
private theorem row14114 : Covered 14114 14115 :=
  one (certified_pair (j:=14114) (d:=69) p3187957373 p3187957511 (by decide +kernel))
private theorem p637937 : Nat.Prime 637937 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (3067, 1)]) (.cons p2 (.cons p13 (.cons p3067 .nil))) (by decide +kernel)
private theorem p3188409127 : Nat.Prime 3188409127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (637937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p637937 .nil))))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4830923 : Nat.Prime 4830923 :=
  certified_prime (a:=2) (f:=[(2, 1), (1291, 1), (1871, 1)]) (.cons p2 (.cons p1291 (.cons p1871 .nil))) (by decide +kernel)
private theorem p3188409181 : Nat.Prime 3188409181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (4830923, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4830923 .nil))))) (by decide +kernel)
private theorem row14115 : Covered 14115 14116 :=
  one (certified_pair (j:=14115) (d:=27) p3188409127 p3188409181 (by decide +kernel))
private theorem p54829 : Nat.Prime 54829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1523, 1)]) (.cons p2 (.cons p3 (.cons p1523 .nil))) (by decide +kernel)
private theorem p548291 : Nat.Prime 548291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (54829, 1)]) (.cons p2 (.cons p5 (.cons p54829 .nil))) (by decide +kernel)
private theorem p3188860457 : Nat.Prime 3188860457 :=
  certified_prime (a:=3) (f:=[(2, 3), (727, 1), (548291, 1)]) (.cons p2 (.cons p727 (.cons p548291 .nil))) (by decide +kernel)
private theorem p9973 : Nat.Prime 9973 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p219407 : Nat.Prime 219407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (9973, 1)]) (.cons p2 (.cons p11 (.cons p9973 .nil))) (by decide +kernel)
private theorem p3188861339 : Nat.Prime 3188861339 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (43, 1), (219407, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p219407 .nil)))) (by decide +kernel)
private theorem row14116 : Covered 14116 14117 :=
  one (certified_pair (j:=14116) (d:=441) p3188860457 p3188861339 (by decide +kernel))
private theorem p14107 : Nat.Prime 14107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p2351 .nil))) (by decide +kernel)
private theorem p2031409 : Nat.Prime 2031409 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (14107, 1)]) (.cons p2 (.cons p3 (.cons p14107 .nil))) (by decide +kernel)
private theorem p3189312131 : Nat.Prime 3189312131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (157, 1), (2031409, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p2031409 .nil)))) (by decide +kernel)
private theorem p46099 : Nat.Prime 46099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p197 .nil)))) (by decide +kernel)
private theorem p3189313217 : Nat.Prime 3189313217 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (47, 1), (46099, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p46099 .nil)))) (by decide +kernel)
private theorem row14117 : Covered 14117 14118 :=
  one (certified_pair (j:=14117) (d:=543) p3189312131 p3189313217 (by decide +kernel))
private theorem p26581369 : Nat.Prime 26581369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (107, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p941 .nil))))) (by decide +kernel)
private theorem p106325477 : Nat.Prime 106325477 :=
  certified_prime (a:=2) (f:=[(2, 2), (26581369, 1)]) (.cons p2 (.cons p26581369 .nil)) (by decide +kernel)
private theorem p3189764311 : Nat.Prime 3189764311 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (106325477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p106325477 .nil)))) (by decide +kernel)
private theorem p265813721 : Nat.Prime 265813721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1493, 1), (4451, 1)]) (.cons p2 (.cons p5 (.cons p1493 (.cons p4451 .nil)))) (by decide +kernel)
private theorem p3189764653 : Nat.Prime 3189764653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (265813721, 1)]) (.cons p2 (.cons p3 (.cons p265813721 .nil))) (by decide +kernel)
private theorem row14118 : Covered 14118 14119 :=
  one (certified_pair (j:=14118) (d:=171) p3189764311 p3189764653 (by decide +kernel))
private theorem p11933 : Nat.Prime 11933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (157, 1)]) (.cons p2 (.cons p19 (.cons p157 .nil))) (by decide +kernel)
private theorem p3190215953 : Nat.Prime 3190215953 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (11, 1), (31, 1), (11933, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p11933 .nil))))) (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p40063 : Nat.Prime 40063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p607 .nil)))) (by decide +kernel)
private theorem p3190216691 : Nat.Prime 3190216691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7963, 1), (40063, 1)]) (.cons p2 (.cons p5 (.cons p7963 (.cons p40063 .nil)))) (by decide +kernel)
private theorem row14119 : Covered 14119 14120 :=
  one (certified_pair (j:=14119) (d:=369) p3190215953 p3190216691 (by decide +kernel))
private theorem p319066819 : Nat.Prime 319066819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (269, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p269 (.cons p911 .nil)))))) (by decide +kernel)
private theorem p3190668191 : Nat.Prime 3190668191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (319066819, 1)]) (.cons p2 (.cons p5 (.cons p319066819 .nil))) (by decide +kernel)
private theorem p3190668197 : Nat.Prime 3190668197 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 2), (463, 2)]) (.cons p2 (.cons p61 (.cons p463 .nil))) (by decide +kernel)
private theorem row14120 : Covered 14120 14121 :=
  one (certified_pair (j:=14120) (d:=3) p3190668191 p3190668197 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p88657 : Nat.Prime 88657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p3191120059 : Nat.Prime 3191120059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (857, 1), (88657, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p857 (.cons p88657 .nil))))) (by decide +kernel)
private theorem p141601 : Nat.Prime 141601 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3191120137 : Nat.Prime 3191120137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (313, 1), (141601, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p141601 .nil)))) (by decide +kernel)
private theorem row14121 : Covered 14121 14122 :=
  one (certified_pair (j:=14121) (d:=39) p3191120059 p3191120137 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p25309 : Nat.Prime 25309 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p556799 : Nat.Prime 556799 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (25309, 1)]) (.cons p2 (.cons p11 (.cons p25309 .nil))) (by decide +kernel)
private theorem p3191571869 : Nat.Prime 3191571869 :=
  certified_prime (a:=2) (f:=[(2, 2), (1433, 1), (556799, 1)]) (.cons p2 (.cons p1433 (.cons p556799 .nil))) (by decide +kernel)
private theorem p1277651 : Nat.Prime 1277651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (11, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p101 .nil))))) (by decide +kernel)
private theorem p3191572199 : Nat.Prime 3191572199 :=
  certified_prime (a:=7) (f:=[(2, 1), (1249, 1), (1277651, 1)]) (.cons p2 (.cons p1249 (.cons p1277651 .nil))) (by decide +kernel)
private theorem row14122 : Covered 14122 14123 :=
  one (certified_pair (j:=14122) (d:=165) p3191571869 p3191572199 (by decide +kernel))
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p1750013 : Nat.Prime 1750013 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (1283, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p1283 .nil)))) (by decide +kernel)
private theorem p21000157 : Nat.Prime 21000157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1750013, 1)]) (.cons p2 (.cons p3 (.cons p1750013 .nil))) (by decide +kernel)
private theorem p1596011933 : Nat.Prime 1596011933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (21000157, 1)]) (.cons p2 (.cons p19 (.cons p21000157 .nil))) (by decide +kernel)
private theorem p3192023867 : Nat.Prime 3192023867 :=
  certified_prime (a:=2) (f:=[(2, 1), (1596011933, 1)]) (.cons p2 (.cons p1596011933 .nil)) (by decide +kernel)
private theorem p966109 : Nat.Prime 966109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p563 .nil))))) (by decide +kernel)
private theorem p3192024137 : Nat.Prime 3192024137 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (59, 1), (966109, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p966109 .nil)))) (by decide +kernel)
private theorem row14123 : Covered 14123 14124 :=
  one (certified_pair (j:=14123) (d:=135) p3192023867 p3192024137 (by decide +kernel))
private theorem p6910121 : Nat.Prime 6910121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (23, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p29 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p3192475903 : Nat.Prime 3192475903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (6910121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p6910121 .nil))))) (by decide +kernel)
private theorem p3192476101 : Nat.Prime 3192476101 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 2), (11, 2), (31, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p2837 .nil)))))) (by decide +kernel)
private theorem row14124 : Covered 14124 14125 :=
  one (certified_pair (j:=14124) (d:=99) p3192475903 p3192476101 (by decide +kernel))
private theorem p421453 : Nat.Prime 421453 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (23, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p509 .nil)))) (by decide +kernel)
private theorem p3192927929 : Nat.Prime 3192927929 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1), (421453, 1)]) (.cons p2 (.cons p947 (.cons p421453 .nil))) (by decide +kernel)
private theorem p56269 : Nat.Prime 56269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p1596464069 : Nat.Prime 1596464069 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (173, 1), (56269, 1)]) (.cons p2 (.cons p41 (.cons p173 (.cons p56269 .nil)))) (by decide +kernel)
private theorem p3192928139 : Nat.Prime 3192928139 :=
  certified_prime (a:=2) (f:=[(2, 1), (1596464069, 1)]) (.cons p2 (.cons p1596464069 .nil)) (by decide +kernel)
private theorem row14125 : Covered 14125 14126 :=
  one (certified_pair (j:=14125) (d:=105) p3192927929 p3192928139 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p53503 : Nat.Prime 53503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p241 .nil)))) (by decide +kernel)
private theorem p3193380059 : Nat.Prime 3193380059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2713, 1), (53503, 1)]) (.cons p2 (.cons p11 (.cons p2713 (.cons p53503 .nil)))) (by decide +kernel)
private theorem p178441 : Nat.Prime 178441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p3193380137 : Nat.Prime 3193380137 :=
  certified_prime (a:=3) (f:=[(2, 3), (2237, 1), (178441, 1)]) (.cons p2 (.cons p2237 (.cons p178441 .nil))) (by decide +kernel)
private theorem row14126 : Covered 14126 14127 :=
  one (certified_pair (j:=14126) (d:=39) p3193380059 p3193380137 (by decide +kernel))
private theorem p42223 : Nat.Prime 42223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3193832167 : Nat.Prime 3193832167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1801, 1), (42223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1801 (.cons p42223 .nil))))) (by decide +kernel)
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p9631 : Nat.Prime 9631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3193832221 : Nat.Prime 3193832221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5527, 1), (9631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5527 (.cons p9631 .nil))))) (by decide +kernel)
private theorem row14127 : Covered 14127 14128 :=
  one (certified_pair (j:=14127) (d:=27) p3193832167 p3193832221 (by decide +kernel))
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p3194284073 : Nat.Prime 3194284073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (227, 1), (4259, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p227 (.cons p4259 .nil))))) (by decide +kernel)
private theorem p13217 : Nat.Prime 13217 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p319428457 : Nat.Prime 319428457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (53, 1), (13217, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 (.cons p13217 .nil))))) (by decide +kernel)
private theorem p3194284571 : Nat.Prime 3194284571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (319428457, 1)]) (.cons p2 (.cons p5 (.cons p319428457 .nil))) (by decide +kernel)
private theorem row14128 : Covered 14128 14129 :=
  one (certified_pair (j:=14128) (d:=249) p3194284073 p3194284571 (by decide +kernel))
private theorem p35569 : Nat.Prime 35569 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p44909 : Nat.Prime 44909 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (109, 1)]) (.cons p2 (.cons p103 (.cons p109 .nil))) (by decide +kernel)
private theorem p3194736443 : Nat.Prime 3194736443 :=
  certified_prime (a:=2) (f:=[(2, 1), (35569, 1), (44909, 1)]) (.cons p2 (.cons p35569 (.cons p44909 .nil))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p108961 : Nat.Prime 108961 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3194736521 : Nat.Prime 3194736521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (733, 1), (108961, 1)]) (.cons p2 (.cons p5 (.cons p733 (.cons p108961 .nil)))) (by decide +kernel)
private theorem row14129 : Covered 14129 14130 :=
  one (certified_pair (j:=14129) (d:=39) p3194736443 p3194736521 (by decide +kernel))
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p3195188251 : Nat.Prime 3195188251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (17, 1), (131, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p131 (.cons p1913 .nil)))))) (by decide +kernel)
private theorem p390419 : Nat.Prime 390419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p353 .nil)))) (by decide +kernel)
private theorem p3195189097 : Nat.Prime 3195189097 :=
  certified_prime (a:=20) (f:=[(2, 3), (3, 1), (11, 1), (31, 1), (390419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p390419 .nil))))) (by decide +kernel)
private theorem row14130 : Covered 14130 14131 :=
  one (certified_pair (j:=14130) (d:=423) p3195188251 p3195189097 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3195640577 : Nat.Prime 3195640577 :=
  certified_prime (a:=3) (f:=[(2, 8), (67, 1), (211, 1), (883, 1)]) (.cons p2 (.cons p67 (.cons p211 (.cons p883 .nil)))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1886447 : Nat.Prime 1886447 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1), (1381, 1)]) (.cons p2 (.cons p683 (.cons p1381 .nil))) (by decide +kernel)
private theorem p3195641219 : Nat.Prime 3195641219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (1886447, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1886447 .nil)))) (by decide +kernel)
private theorem row14131 : Covered 14131 14132 :=
  one (certified_pair (j:=14131) (d:=321) p3195640577 p3195641219 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p9421 : Nat.Prime 9421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p94002739 : Nat.Prime 94002739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1663, 1), (9421, 1)]) (.cons p2 (.cons p3 (.cons p1663 (.cons p9421 .nil)))) (by decide +kernel)
private theorem p3196093127 : Nat.Prime 3196093127 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (94002739, 1)]) (.cons p2 (.cons p17 (.cons p94002739 .nil))) (by decide +kernel)
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p3196093181 : Nat.Prime 3196093181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (151, 1), (4877, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p151 (.cons p4877 .nil)))))) (by decide +kernel)
private theorem row14132 : Covered 14132 14133 :=
  one (certified_pair (j:=14132) (d:=27) p3196093127 p3196093181 (by decide +kernel))
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p53275757 : Nat.Prime 53275757 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1), (8803, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p8803 .nil)))) (by decide +kernel)
private theorem p3196545421 : Nat.Prime 3196545421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (53275757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53275757 .nil)))) (by decide +kernel)
private theorem p13009 : Nat.Prime 13009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p3196545463 : Nat.Prime 3196545463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (73, 1), (13009, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p73 (.cons p13009 .nil)))))) (by decide +kernel)
private theorem row14133 : Covered 14133 14134 :=
  one (certified_pair (j:=14133) (d:=21) p3196545421 p3196545463 (by decide +kernel))
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p114178489 : Nat.Prime 114178489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (673, 1), (7069, 1)]) (.cons p2 (.cons p3 (.cons p673 (.cons p7069 .nil)))) (by decide +kernel)
private theorem p3196997693 : Nat.Prime 3196997693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (114178489, 1)]) (.cons p2 (.cons p7 (.cons p114178489 .nil))) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p3196997831 : Nat.Prime 3196997831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (4079, 1), (6029, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4079 (.cons p6029 .nil))))) (by decide +kernel)
private theorem row14134 : Covered 14134 14135 :=
  one (certified_pair (j:=14134) (d:=69) p3196997693 p3196997831 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p33377 : Nat.Prime 33377 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p3197449847 : Nat.Prime 3197449847 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (2521, 1), (33377, 1)]) (.cons p2 (.cons p19 (.cons p2521 (.cons p33377 .nil)))) (by decide +kernel)
private theorem p14639 : Nat.Prime 14639 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (563, 1)]) (.cons p2 (.cons p13 (.cons p563 .nil))) (by decide +kernel)
private theorem p3197450381 : Nat.Prime 3197450381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (163, 1), (14639, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p163 (.cons p14639 .nil))))) (by decide +kernel)
private theorem row14135 : Covered 14135 14136 :=
  one (certified_pair (j:=14135) (d:=267) p3197449847 p3197450381 (by decide +kernel))
private theorem p12893 : Nat.Prime 12893 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (293, 1)]) (.cons p2 (.cons p11 (.cons p293 .nil))) (by decide +kernel)
private theorem p3197902363 : Nat.Prime 3197902363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (617, 1), (12893, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p617 (.cons p12893 .nil))))) (by decide +kernel)
private theorem p571871 : Nat.Prime 571871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (53, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3197902633 : Nat.Prime 3197902633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (233, 1), (571871, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p571871 .nil)))) (by decide +kernel)
private theorem row14136 : Covered 14136 14137 :=
  one (certified_pair (j:=14136) (d:=135) p3197902363 p3197902633 (by decide +kernel))
private theorem p1057657 : Nat.Prime 1057657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p347 .nil)))) (by decide +kernel)
private theorem p57113479 : Nat.Prime 57113479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (1057657, 1)]) (.cons p2 (.cons p3 (.cons p1057657 .nil))) (by decide +kernel)
private theorem p1599177413 : Nat.Prime 1599177413 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (57113479, 1)]) (.cons p2 (.cons p7 (.cons p57113479 .nil))) (by decide +kernel)
private theorem p3198354827 : Nat.Prime 3198354827 :=
  certified_prime (a:=2) (f:=[(2, 1), (1599177413, 1)]) (.cons p2 (.cons p1599177413 .nil)) (by decide +kernel)
private theorem p639671 : Nat.Prime 639671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (47, 1), (1361, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p3198355001 : Nat.Prime 3198355001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 4), (639671, 1)]) (.cons p2 (.cons p5 (.cons p639671 .nil))) (by decide +kernel)
private theorem row14137 : Covered 14137 14138 :=
  one (certified_pair (j:=14137) (d:=87) p3198354827 p3198355001 (by decide +kernel))
private theorem p10243 : Nat.Prime 10243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p3198806957 : Nat.Prime 3198806957 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (773, 1), (10243, 1)]) (.cons p2 (.cons p101 (.cons p773 (.cons p10243 .nil)))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3198807767 : Nat.Prime 3198807767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (859, 1), (24181, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p859 (.cons p24181 .nil))))) (by decide +kernel)
private theorem row14138 : Covered 14138 14139 :=
  one (certified_pair (j:=14138) (d:=405) p3198806957 p3198807767 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p27061 : Nat.Prime 27061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p266604973 : Nat.Prime 266604973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (821, 1), (27061, 1)]) (.cons p2 (.cons p3 (.cons p821 (.cons p27061 .nil)))) (by decide +kernel)
private theorem p3199259677 : Nat.Prime 3199259677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (266604973, 1)]) (.cons p2 (.cons p3 (.cons p266604973 .nil))) (by decide +kernel)
private theorem p1090409 : Nat.Prime 1090409 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (12391, 1)]) (.cons p2 (.cons p11 (.cons p12391 .nil))) (by decide +kernel)
private theorem p3199260007 : Nat.Prime 3199260007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (163, 1), (1090409, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1090409 .nil)))) (by decide +kernel)
private theorem row14139 : Covered 14139 14140 :=
  one (certified_pair (j:=14139) (d:=165) p3199259677 p3199260007 (by decide +kernel))
private theorem p40153 : Nat.Prime 40153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p228550877 : Nat.Prime 228550877 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1), (40153, 1)]) (.cons p2 (.cons p1423 (.cons p40153 .nil))) (by decide +kernel)
private theorem p3199712279 : Nat.Prime 3199712279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (228550877, 1)]) (.cons p2 (.cons p7 (.cons p228550877 .nil))) (by decide +kernel)
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3199712429 : Nat.Prime 3199712429 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (8377, 1), (8681, 1)]) (.cons p2 (.cons p11 (.cons p8377 (.cons p8681 .nil)))) (by decide +kernel)
private theorem row14140 : Covered 14140 14141 :=
  one (certified_pair (j:=14140) (d:=75) p3199712279 p3199712429 (by decide +kernel))
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p3200164787 : Nat.Prime 3200164787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (2099, 1), (8377, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2099 (.cons p8377 .nil))))) (by decide +kernel)
private theorem p3200165009 : Nat.Prime 3200165009 :=
  certified_prime (a:=3) (f:=[(2, 4), (109, 1), (1171, 1), (1567, 1)]) (.cons p2 (.cons p109 (.cons p1171 (.cons p1567 .nil)))) (by decide +kernel)
private theorem row14141 : Covered 14141 14142 :=
  one (certified_pair (j:=14141) (d:=111) p3200164787 p3200165009 (by decide +kernel))
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p3200617111 : Nat.Prime 3200617111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (89, 1), (16421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p89 (.cons p16421 .nil)))))) (by decide +kernel)
private theorem p19319 : Nat.Prime 19319 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (743, 1)]) (.cons p2 (.cons p13 (.cons p743 .nil))) (by decide +kernel)
private theorem p6838927 : Nat.Prime 6838927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (19319, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p19319 .nil)))) (by decide +kernel)
private theorem p3200617837 : Nat.Prime 3200617837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (6838927, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6838927 .nil)))) (by decide +kernel)
private theorem row14142 : Covered 14142 14143 :=
  one (certified_pair (j:=14142) (d:=363) p3200617111 p3200617837 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p47903 : Nat.Prime 47903 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (557, 1)]) (.cons p2 (.cons p43 (.cons p557 .nil))) (by decide +kernel)
private theorem p3201070073 : Nat.Prime 3201070073 :=
  certified_prime (a:=3) (f:=[(2, 3), (8353, 1), (47903, 1)]) (.cons p2 (.cons p8353 (.cons p47903 .nil))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p15733 : Nat.Prime 15733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p94399 : Nat.Prime 94399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15733, 1)]) (.cons p2 (.cons p3 (.cons p15733 .nil))) (by decide +kernel)
private theorem p3201070091 : Nat.Prime 3201070091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3391, 1), (94399, 1)]) (.cons p2 (.cons p5 (.cons p3391 (.cons p94399 .nil)))) (by decide +kernel)
private theorem row14143 : Covered 14143 14144 :=
  one (certified_pair (j:=14143) (d:=9) p3201070073 p3201070091 (by decide +kernel))
private theorem p248257 : Nat.Prime 248257 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p30783869 : Nat.Prime 30783869 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (248257, 1)]) (.cons p2 (.cons p31 (.cons p248257 .nil))) (by decide +kernel)
private theorem p3201522377 : Nat.Prime 3201522377 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (30783869, 1)]) (.cons p2 (.cons p13 (.cons p30783869 .nil))) (by decide +kernel)
private theorem p3201523067 : Nat.Prime 3201523067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (239, 1), (50359, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p239 (.cons p50359 .nil))))) (by decide +kernel)
private theorem row14144 : Covered 14144 14145 :=
  one (certified_pair (j:=14144) (d:=345) p3201522377 p3201523067 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p487363 : Nat.Prime 487363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1889 .nil)))) (by decide +kernel)
private theorem p3201974911 : Nat.Prime 3201974911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1), (487363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p487363 .nil))))) (by decide +kernel)
private theorem p96643 : Nat.Prime 96643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p3201975877 : Nat.Prime 3201975877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (251, 1), (96643, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 (.cons p96643 .nil))))) (by decide +kernel)
private theorem row14145 : Covered 14145 14146 :=
  one (certified_pair (j:=14145) (d:=483) p3201974911 p3201975877 (by decide +kernel))
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p14143 : Nat.Prime 14143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p2357 .nil))) (by decide +kernel)
private theorem p3202427777 : Nat.Prime 3202427777 :=
  certified_prime (a:=3) (f:=[(2, 7), (29, 1), (61, 1), (14143, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p14143 .nil)))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p3202428419 : Nat.Prime 3202428419 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 3), (739, 1), (6317, 1)]) (.cons p2 (.cons p7 (.cons p739 (.cons p6317 .nil)))) (by decide +kernel)
private theorem row14146 : Covered 14146 14147 :=
  one (certified_pair (j:=14146) (d:=321) p3202427777 p3202428419 (by decide +kernel))
private theorem p3202879751 : Nat.Prime 3202879751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (7, 1), (263, 1), (6959, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 (.cons p6959 .nil))))) (by decide +kernel)
private theorem p3202881917 : Nat.Prime 3202881917 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (29, 1), (199, 1), (821, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p199 (.cons p821 .nil))))) (by decide +kernel)
private theorem row14147 : Covered 14147 14148 :=
  one (certified_pair (j:=14147) (d:=1083) p3202879751 p3202881917 (by decide +kernel))
private theorem p3203333281 : Nat.Prime 3203333281 :=
  certified_prime (a:=26) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (23, 1), (41, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p41 (.cons p337 .nil))))))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p2215307 : Nat.Prime 2215307 :=
  certified_prime (a:=2) (f:=[(2, 1), (1019, 1), (1087, 1)]) (.cons p2 (.cons p1019 (.cons p1087 .nil))) (by decide +kernel)
private theorem p3203333923 : Nat.Prime 3203333923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1), (2215307, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p2215307 .nil)))) (by decide +kernel)
private theorem row14148 : Covered 14148 14149 :=
  one (certified_pair (j:=14148) (d:=321) p3203333281 p3203333923 (by decide +kernel))
private theorem p9829 : Nat.Prime 9829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p864953 : Nat.Prime 864953 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (9829, 1)]) (.cons p2 (.cons p11 (.cons p9829 .nil))) (by decide +kernel)
private theorem p3203785913 : Nat.Prime 3203785913 :=
  certified_prime (a:=3) (f:=[(2, 3), (463, 1), (864953, 1)]) (.cons p2 (.cons p463 (.cons p864953 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10949 : Nat.Prime 10949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3203786891 : Nat.Prime 3203786891 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (1009, 1), (10949, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1009 (.cons p10949 .nil))))) (by decide +kernel)
private theorem row14149 : Covered 14149 14150 :=
  one (certified_pair (j:=14149) (d:=489) p3203785913 p3203786891 (by decide +kernel))
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11239 : Nat.Prime 11239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p3204238901 : Nat.Prime 3204238901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (2851, 1), (11239, 1)]) (.cons p2 (.cons p5 (.cons p2851 (.cons p11239 .nil)))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p3204239567 : Nat.Prime 3204239567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (103, 1), (367, 1), (3853, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p367 (.cons p3853 .nil))))) (by decide +kernel)
private theorem row14150 : Covered 14150 14151 :=
  one (certified_pair (j:=14150) (d:=333) p3204238901 p3204239567 (by decide +kernel))
private theorem p31751 : Nat.Prime 31751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p3204691933 : Nat.Prime 3204691933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (647, 1), (31751, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p647 (.cons p31751 .nil))))) (by decide +kernel)
private theorem p3204692263 : Nat.Prime 3204692263 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (59, 1), (73, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p73 (.cons p1531 .nil))))) (by decide +kernel)
private theorem row14151 : Covered 14151 14152 :=
  one (certified_pair (j:=14151) (d:=165) p3204691933 p3204692263 (by decide +kernel))
private theorem p14843 : Nat.Prime 14843 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (181, 1)]) (.cons p2 (.cons p41 (.cons p181 .nil))) (by decide +kernel)
private theorem p474977 : Nat.Prime 474977 :=
  certified_prime (a:=3) (f:=[(2, 5), (14843, 1)]) (.cons p2 (.cons p14843 .nil)) (by decide +kernel)
private theorem p1602572399 : Nat.Prime 1602572399 :=
  certified_prime (a:=17) (f:=[(2, 1), (7, 1), (241, 1), (474977, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p474977 .nil)))) (by decide +kernel)
private theorem p3205144799 : Nat.Prime 3205144799 :=
  certified_prime (a:=17) (f:=[(2, 1), (1602572399, 1)]) (.cons p2 (.cons p1602572399 .nil)) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p3205145189 : Nat.Prime 3205145189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (883, 1), (6823, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p883 (.cons p6823 .nil))))) (by decide +kernel)
private theorem row14152 : Covered 14152 14153 :=
  one (certified_pair (j:=14152) (d:=195) p3205144799 p3205145189 (by decide +kernel))
private theorem p1374613 : Nat.Prime 1374613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (6029, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6029 .nil)))) (by decide +kernel)
private theorem p3205597517 : Nat.Prime 3205597517 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1), (1374613, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p1374613 .nil)))) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p414053 : Nat.Prime 414053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (6089, 1)]) (.cons p2 (.cons p17 (.cons p6089 .nil))) (by decide +kernel)
private theorem p3205598327 : Nat.Prime 3205598327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (79, 1), (414053, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p414053 .nil)))) (by decide +kernel)
private theorem row14153 : Covered 14153 14154 :=
  one (certified_pair (j:=14153) (d:=405) p3205597517 p3205598327 (by decide +kernel))
private theorem p3206050537 : Nat.Prime 3206050537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (293, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p293 (.cons p2063 .nil)))))) (by decide +kernel)
private theorem p77813 : Nat.Prime 77813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p3206051227 : Nat.Prime 3206051227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (109, 1), (77813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p77813 .nil))))) (by decide +kernel)
private theorem row14154 : Covered 14154 14155 :=
  one (certified_pair (j:=14154) (d:=345) p3206050537 p3206051227 (by decide +kernel))
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p26879 : Nat.Prime 26879 :=
  certified_prime (a:=13) (f:=[(2, 1), (89, 1), (151, 1)]) (.cons p2 (.cons p89 (.cons p151 .nil))) (by decide +kernel)
private theorem p3206503427 : Nat.Prime 3206503427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8521, 1), (26879, 1)]) (.cons p2 (.cons p7 (.cons p8521 (.cons p26879 .nil)))) (by decide +kernel)
private theorem p14153 : Nat.Prime 14153 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p5010163 : Nat.Prime 5010163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (14153, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p14153 .nil)))) (by decide +kernel)
private theorem p3206504321 : Nat.Prime 3206504321 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (5010163, 1)]) (.cons p2 (.cons p5 (.cons p5010163 .nil))) (by decide +kernel)
private theorem row14155 : Covered 14155 14156 :=
  one (certified_pair (j:=14155) (d:=447) p3206503427 p3206504321 (by decide +kernel))
private theorem p146423 : Nat.Prime 146423 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (409, 1)]) (.cons p2 (.cons p179 (.cons p409 .nil))) (by decide +kernel)
private theorem p3206956547 : Nat.Prime 3206956547 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (233, 1), (146423, 1)]) (.cons p2 (.cons p47 (.cons p233 (.cons p146423 .nil)))) (by decide +kernel)
private theorem p267961 : Nat.Prime 267961 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p3206957249 : Nat.Prime 3206957249 :=
  certified_prime (a:=6) (f:=[(2, 6), (11, 1), (17, 1), (267961, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p267961 .nil)))) (by decide +kernel)
private theorem row14156 : Covered 14156 14157 :=
  one (certified_pair (j:=14156) (d:=351) p3206956547 p3206957249 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p541061 : Nat.Prime 541061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (2081, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2081 .nil)))) (by decide +kernel)
private theorem p3207409609 : Nat.Prime 3207409609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (19, 1), (541061, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p541061 .nil))))) (by decide +kernel)
private theorem p8501 : Nat.Prime 8501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 3), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p3207410299 : Nat.Prime 3207410299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (17, 1), (137, 1), (8501, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 (.cons p8501 .nil))))) (by decide +kernel)
private theorem row14157 : Covered 14157 14158 :=
  one (certified_pair (j:=14157) (d:=345) p3207409609 p3207410299 (by decide +kernel))
private theorem p37159 : Nat.Prime 37159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p563 .nil)))) (by decide +kernel)
private theorem p801965539 : Nat.Prime 801965539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (109, 1), (37159, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p37159 .nil))))) (by decide +kernel)
private theorem p3207862157 : Nat.Prime 3207862157 :=
  certified_prime (a:=2) (f:=[(2, 2), (801965539, 1)]) (.cons p2 (.cons p801965539 .nil)) (by decide +kernel)
private theorem p38447 : Nat.Prime 38447 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (409, 1)]) (.cons p2 (.cons p47 (.cons p409 .nil))) (by decide +kernel)
private theorem p94348939 : Nat.Prime 94348939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (409, 1), (38447, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p38447 .nil)))) (by decide +kernel)
private theorem p3207863927 : Nat.Prime 3207863927 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (94348939, 1)]) (.cons p2 (.cons p17 (.cons p94348939 .nil))) (by decide +kernel)
private theorem row14158 : Covered 14158 14159 :=
  one (certified_pair (j:=14158) (d:=885) p3207862157 p3207863927 (by decide +kernel))
private theorem p16368959 : Nat.Prime 16368959 :=
  certified_prime (a:=47) (f:=[(2, 1), (79, 1), (211, 1), (491, 1)]) (.cons p2 (.cons p79 (.cons p211 (.cons p491 .nil)))) (by decide +kernel)
private theorem p32737919 : Nat.Prime 32737919 :=
  certified_prime (a:=7) (f:=[(2, 1), (16368959, 1)]) (.cons p2 (.cons p16368959 .nil)) (by decide +kernel)
private theorem p3208316063 : Nat.Prime 3208316063 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (32737919, 1)]) (.cons p2 (.cons p7 (.cons p32737919 .nil))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p33413 : Nat.Prime 33413 :=
  certified_prime (a:=2) (f:=[(2, 2), (8353, 1)]) (.cons p2 (.cons p8353 .nil)) (by decide +kernel)
private theorem p3208316261 : Nat.Prime 3208316261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4801, 1), (33413, 1)]) (.cons p2 (.cons p5 (.cons p4801 (.cons p33413 .nil)))) (by decide +kernel)
private theorem row14159 : Covered 14159 14160 :=
  one (certified_pair (j:=14159) (d:=99) p3208316063 p3208316261 (by decide +kernel))
private theorem p13397 : Nat.Prime 13397 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p197 .nil))) (by decide +kernel)
private theorem p3208769059 : Nat.Prime 3208769059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (191, 1), (13397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p191 (.cons p13397 .nil)))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p10501 : Nat.Prime 10501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3208769569 : Nat.Prime 3208769569 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (1061, 1), (10501, 1)]) (.cons p2 (.cons p3 (.cons p1061 (.cons p10501 .nil)))) (by decide +kernel)
private theorem row14160 : Covered 14160 14161 :=
  one (certified_pair (j:=14160) (d:=255) p3208769059 p3208769569 (by decide +kernel))
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5650039 : Nat.Prime 5650039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1), (4421, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p4421 .nil)))) (by decide +kernel)
private theorem p3209222153 : Nat.Prime 3209222153 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (5650039, 1)]) (.cons p2 (.cons p71 (.cons p5650039 .nil))) (by decide +kernel)
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p3209222843 : Nat.Prime 3209222843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (9419, 1), (24337, 1)]) (.cons p2 (.cons p7 (.cons p9419 (.cons p24337 .nil)))) (by decide +kernel)
private theorem row14161 : Covered 14161 14162 :=
  one (certified_pair (j:=14161) (d:=345) p3209222153 p3209222843 (by decide +kernel))
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3655667 : Nat.Prime 3655667 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (11353, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p11353 .nil)))) (by decide +kernel)
private theorem p3209675627 : Nat.Prime 3209675627 :=
  certified_prime (a:=2) (f:=[(2, 1), (439, 1), (3655667, 1)]) (.cons p2 (.cons p439 (.cons p3655667 .nil))) (by decide +kernel)
private theorem p8024189 : Nat.Prime 8024189 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (79, 1), (379, 1)]) (.cons p2 (.cons p67 (.cons p79 (.cons p379 .nil)))) (by decide +kernel)
private theorem p16048379 : Nat.Prime 16048379 :=
  certified_prime (a:=2) (f:=[(2, 1), (8024189, 1)]) (.cons p2 (.cons p8024189 .nil)) (by decide +kernel)
private theorem p3209675801 : Nat.Prime 3209675801 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (16048379, 1)]) (.cons p2 (.cons p5 (.cons p16048379 .nil))) (by decide +kernel)
private theorem row14162 : Covered 14162 14163 :=
  one (certified_pair (j:=14162) (d:=87) p3209675627 p3209675801 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p26711 : Nat.Prime 26711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p2671 .nil))) (by decide +kernel)
private theorem p3210127981 : Nat.Prime 3210127981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (2003, 1), (26711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2003 (.cons p26711 .nil))))) (by decide +kernel)
private theorem p1714813 : Nat.Prime 1714813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (1181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p535021657 : Nat.Prime 535021657 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (1714813, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1714813 .nil)))) (by decide +kernel)
private theorem p3210129943 : Nat.Prime 3210129943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (535021657, 1)]) (.cons p2 (.cons p3 (.cons p535021657 .nil))) (by decide +kernel)
private theorem row14163 : Covered 14163 14164 :=
  one (certified_pair (j:=14163) (d:=981) p3210127981 p3210129943 (by decide +kernel))
private theorem p40132273 : Nat.Prime 40132273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (59, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 (.cons p383 .nil))))) (by decide +kernel)
private theorem p160529093 : Nat.Prime 160529093 :=
  certified_prime (a:=2) (f:=[(2, 2), (40132273, 1)]) (.cons p2 (.cons p40132273 .nil)) (by decide +kernel)
private theorem p3210581861 : Nat.Prime 3210581861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (160529093, 1)]) (.cons p2 (.cons p5 (.cons p160529093 .nil))) (by decide +kernel)
private theorem p9923 : Nat.Prime 9923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (41, 1)]) (.cons p2 (.cons p11 (.cons p41 .nil))) (by decide +kernel)
private theorem p59539 : Nat.Prime 59539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9923, 1)]) (.cons p2 (.cons p3 (.cons p9923 .nil))) (by decide +kernel)
private theorem p2024327 : Nat.Prime 2024327 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (59539, 1)]) (.cons p2 (.cons p17 (.cons p59539 .nil))) (by decide +kernel)
private theorem p3210582623 : Nat.Prime 3210582623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (61, 1), (2024327, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p2024327 .nil)))) (by decide +kernel)
private theorem row14164 : Covered 14164 14165 :=
  one (certified_pair (j:=14164) (d:=381) p3210581861 p3210582623 (by decide +kernel))
private theorem p698051 : Nat.Prime 698051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (23, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p607 .nil)))) (by decide +kernel)
private theorem p160551731 : Nat.Prime 160551731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (698051, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p698051 .nil)))) (by decide +kernel)
private theorem p3211034621 : Nat.Prime 3211034621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (160551731, 1)]) (.cons p2 (.cons p5 (.cons p160551731 .nil))) (by decide +kernel)
private theorem p140453 : Nat.Prime 140453 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3211036487 : Nat.Prime 3211036487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (71, 1), (140453, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p71 (.cons p140453 .nil))))) (by decide +kernel)
private theorem row14165 : Covered 14165 14166 :=
  one (certified_pair (j:=14165) (d:=933) p3211034621 p3211036487 (by decide +kernel))
private theorem p3211488829 : Nat.Prime 3211488829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1063, 1), (83921, 1)]) (.cons p2 (.cons p3 (.cons p1063 (.cons p83921 .nil)))) (by decide +kernel)
private theorem p122147 : Nat.Prime 122147 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (389, 1)]) (.cons p2 (.cons p157 (.cons p389 .nil))) (by decide +kernel)
private theorem p76464023 : Nat.Prime 76464023 :=
  certified_prime (a:=5) (f:=[(2, 1), (313, 1), (122147, 1)]) (.cons p2 (.cons p313 (.cons p122147 .nil))) (by decide +kernel)
private theorem p3211488967 : Nat.Prime 3211488967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (76464023, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p76464023 .nil)))) (by decide +kernel)
private theorem row14166 : Covered 14166 14167 :=
  one (certified_pair (j:=14166) (d:=69) p3211488829 p3211488967 (by decide +kernel))
private theorem p1298279 : Nat.Prime 1298279 :=
  certified_prime (a:=11) (f:=[(2, 1), (563, 1), (1153, 1)]) (.cons p2 (.cons p563 (.cons p1153 .nil))) (by decide +kernel)
private theorem p3211942247 : Nat.Prime 3211942247 :=
  certified_prime (a:=5) (f:=[(2, 1), (1237, 1), (1298279, 1)]) (.cons p2 (.cons p1237 (.cons p1298279 .nil))) (by decide +kernel)
private theorem p3211942301 : Nat.Prime 3211942301 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 2), (7, 1), (59, 1), (83, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p83 (.cons p937 .nil)))))) (by decide +kernel)
private theorem row14167 : Covered 14167 14168 :=
  one (certified_pair (j:=14167) (d:=27) p3211942247 p3211942301 (by decide +kernel))
private theorem p172561 : Nat.Prime 172561 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p719 .nil)))) (by decide +kernel)
private theorem p3212395577 : Nat.Prime 3212395577 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (179, 1), (172561, 1)]) (.cons p2 (.cons p13 (.cons p179 (.cons p172561 .nil)))) (by decide +kernel)
private theorem p67343 : Nat.Prime 67343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3061, 1)]) (.cons p2 (.cons p11 (.cons p3061 .nil))) (by decide +kernel)
private theorem p3212395787 : Nat.Prime 3212395787 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (61, 1), (67343, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p61 (.cons p67343 .nil))))) (by decide +kernel)
private theorem row14168 : Covered 14168 14169 :=
  one (certified_pair (j:=14168) (d:=105) p3212395577 p3212395787 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p19832401 : Nat.Prime 19832401 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 2), (7, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p787 .nil))))) (by decide +kernel)
private theorem p3212848963 : Nat.Prime 3212848963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (19832401, 1)]) (.cons p2 (.cons p3 (.cons p19832401 .nil))) (by decide +kernel)
private theorem p3212849281 : Nat.Prime 3212849281 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (1171, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1171 (.cons p1429 .nil))))) (by decide +kernel)
private theorem row14169 : Covered 14169 14170 :=
  one (certified_pair (j:=14169) (d:=159) p3212848963 p3212849281 (by decide +kernel))
private theorem p10855751 : Nat.Prime 10855751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (173, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p251 .nil)))) (by decide +kernel)
private theorem p3213302297 : Nat.Prime 3213302297 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (10855751, 1)]) (.cons p2 (.cons p37 (.cons p10855751 .nil))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3213302891 : Nat.Prime 3213302891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 3), (223, 1), (4201, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p223 (.cons p4201 .nil))))) (by decide +kernel)
private theorem row14170 : Covered 14170 14171 :=
  one (certified_pair (j:=14170) (d:=297) p3213302297 p3213302891 (by decide +kernel))
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p14591 : Nat.Prime 14591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p1459 .nil))) (by decide +kernel)
private theorem p3213755297 : Nat.Prime 3213755297 :=
  certified_prime (a:=3) (f:=[(2, 5), (6883, 1), (14591, 1)]) (.cons p2 (.cons p6883 (.cons p14591 .nil))) (by decide +kernel)
private theorem p93701 : Nat.Prime 93701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p3213756899 : Nat.Prime 3213756899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1559, 1), (93701, 1)]) (.cons p2 (.cons p11 (.cons p1559 (.cons p93701 .nil)))) (by decide +kernel)
private theorem row14171 : Covered 14171 14172 :=
  one (certified_pair (j:=14171) (d:=801) p3213755297 p3213756899 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p3214209571 : Nat.Prime 3214209571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (359, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p359 (.cons p2087 .nil))))))) (by decide +kernel)
private theorem p33481351 : Nat.Prime 33481351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (7, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p3214209697 : Nat.Prime 3214209697 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (33481351, 1)]) (.cons p2 (.cons p3 (.cons p33481351 .nil))) (by decide +kernel)
private theorem row14172 : Covered 14172 14173 :=
  one (certified_pair (j:=14172) (d:=63) p3214209571 p3214209697 (by decide +kernel))
private theorem p155719 : Nat.Prime 155719 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (41, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p211 .nil)))) (by decide +kernel)
private theorem p3214663037 : Nat.Prime 3214663037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (397, 1), (155719, 1)]) (.cons p2 (.cons p13 (.cons p397 (.cons p155719 .nil)))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p67213 : Nat.Prime 67213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1867, 1)]) (.cons p2 (.cons p3 (.cons p1867 .nil))) (by decide +kernel)
private theorem p1607331683 : Nat.Prime 1607331683 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1087, 1), (67213, 1)]) (.cons p2 (.cons p11 (.cons p1087 (.cons p67213 .nil)))) (by decide +kernel)
private theorem p3214663367 : Nat.Prime 3214663367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1607331683, 1)]) (.cons p2 (.cons p1607331683 .nil)) (by decide +kernel)
private theorem row14173 : Covered 14173 14174 :=
  one (certified_pair (j:=14173) (d:=165) p3214663037 p3214663367 (by decide +kernel))
private theorem p29947 : Nat.Prime 29947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p479153 : Nat.Prime 479153 :=
  certified_prime (a:=3) (f:=[(2, 4), (29947, 1)]) (.cons p2 (.cons p29947 .nil)) (by decide +kernel)
private theorem p3215116631 : Nat.Prime 3215116631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (61, 1), (479153, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 (.cons p479153 .nil))))) (by decide +kernel)
private theorem p83579 : Nat.Prime 83579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3215116973 : Nat.Prime 3215116973 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (163, 1), (83579, 1)]) (.cons p2 (.cons p59 (.cons p163 (.cons p83579 .nil)))) (by decide +kernel)
private theorem row14174 : Covered 14174 14175 :=
  one (certified_pair (j:=14174) (d:=171) p3215116631 p3215116973 (by decide +kernel))
private theorem p798701 : Nat.Prime 798701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p3215570227 : Nat.Prime 3215570227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (61, 1), (798701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p798701 .nil))))) (by decide +kernel)
private theorem p705169 : Nat.Prime 705169 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3215570641 : Nat.Prime 3215570641 :=
  certified_prime (a:=59) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (705169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p705169 .nil))))) (by decide +kernel)
private theorem row14175 : Covered 14175 14176 :=
  one (certified_pair (j:=14175) (d:=207) p3215570227 p3215570641 (by decide +kernel))
private theorem p1608011969 : Nat.Prime 1608011969 :=
  certified_prime (a:=3) (f:=[(2, 6), (223, 1), (307, 1), (367, 1)]) (.cons p2 (.cons p223 (.cons p307 (.cons p367 .nil)))) (by decide +kernel)
private theorem p3216023939 : Nat.Prime 3216023939 :=
  certified_prime (a:=2) (f:=[(2, 1), (1608011969, 1)]) (.cons p2 (.cons p1608011969 .nil)) (by decide +kernel)
private theorem p3216024257 : Nat.Prime 3216024257 :=
  certified_prime (a:=3) (f:=[(2, 6), (41, 1), (47, 1), (89, 1), (293, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p89 (.cons p293 .nil))))) (by decide +kernel)
private theorem row14176 : Covered 14176 14177 :=
  one (certified_pair (j:=14176) (d:=159) p3216023939 p3216024257 (by decide +kernel))
private theorem p2950897 : Nat.Prime 2950897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (4729, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4729 .nil)))) (by decide +kernel)
private theorem p3216477731 : Nat.Prime 3216477731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1), (2950897, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p2950897 .nil)))) (by decide +kernel)
private theorem p145463 : Nat.Prime 145463 :=
  certified_prime (a:=5) (f:=[(2, 1), (257, 1), (283, 1)]) (.cons p2 (.cons p257 (.cons p283 .nil))) (by decide +kernel)
private theorem p3216477857 : Nat.Prime 3216477857 :=
  certified_prime (a:=3) (f:=[(2, 5), (691, 1), (145463, 1)]) (.cons p2 (.cons p691 (.cons p145463 .nil))) (by decide +kernel)
private theorem row14177 : Covered 14177 14178 :=
  one (certified_pair (j:=14177) (d:=63) p3216477731 p3216477857 (by decide +kernel))
private theorem p443837 : Nat.Prime 443837 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (61, 1), (107, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3550697 : Nat.Prime 3550697 :=
  certified_prime (a:=3) (f:=[(2, 3), (443837, 1)]) (.cons p2 (.cons p443837 .nil)) (by decide +kernel)
private theorem p3216931483 : Nat.Prime 3216931483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (3550697, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p3550697 .nil)))) (by decide +kernel)
private theorem p8935921 : Nat.Prime 8935921 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 4), (5, 1), (7, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p197 .nil))))) (by decide +kernel)
private theorem p3216931561 : Nat.Prime 3216931561 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (8935921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8935921 .nil)))) (by decide +kernel)
private theorem row14178 : Covered 14178 14179 :=
  one (certified_pair (j:=14178) (d:=39) p3216931483 p3216931561 (by decide +kernel))
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p267803 : Nat.Prime 267803 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1), (457, 1)]) (.cons p2 (.cons p293 (.cons p457 .nil))) (by decide +kernel)
private theorem p3217385243 : Nat.Prime 3217385243 :=
  certified_prime (a:=2) (f:=[(2, 1), (6007, 1), (267803, 1)]) (.cons p2 (.cons p6007 (.cons p267803 .nil))) (by decide +kernel)
private theorem p127877 : Nat.Prime 127877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4567, 1)]) (.cons p2 (.cons p7 (.cons p4567 .nil))) (by decide +kernel)
private theorem p3217385321 : Nat.Prime 3217385321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (37, 1), (127877, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p127877 .nil))))) (by decide +kernel)
private theorem row14179 : Covered 14179 14180 :=
  one (certified_pair (j:=14179) (d:=39) p3217385243 p3217385321 (by decide +kernel))
private theorem p7867 : Nat.Prime 7867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p40903 : Nat.Prime 40903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p401 .nil)))) (by decide +kernel)
private theorem p3217839011 : Nat.Prime 3217839011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7867, 1), (40903, 1)]) (.cons p2 (.cons p5 (.cons p7867 (.cons p40903 .nil)))) (by decide +kernel)
private theorem p100557473 : Nat.Prime 100557473 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (317, 1), (431, 1)]) (.cons p2 (.cons p23 (.cons p317 (.cons p431 .nil)))) (by decide +kernel)
private theorem p3217839137 : Nat.Prime 3217839137 :=
  certified_prime (a:=3) (f:=[(2, 5), (100557473, 1)]) (.cons p2 (.cons p100557473 .nil)) (by decide +kernel)
private theorem row14180 : Covered 14180 14181 :=
  one (certified_pair (j:=14180) (d:=63) p3217839011 p3217839137 (by decide +kernel))
private theorem p16254001 : Nat.Prime 16254001 :=
  certified_prime (a:=34) (f:=[(2, 4), (3, 3), (5, 3), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p3218292199 : Nat.Prime 3218292199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (16254001, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p16254001 .nil)))) (by decide +kernel)
private theorem p3218293597 : Nat.Prime 3218293597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 2), (37, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 (.cons p3583 .nil)))))) (by decide +kernel)
private theorem row14181 : Covered 14181 14182 :=
  one (certified_pair (j:=14181) (d:=699) p3218292199 p3218293597 (by decide +kernel))
private theorem p18371 : Nat.Prime 18371 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p167 .nil)))) (by decide +kernel)
private theorem p3218746169 : Nat.Prime 3218746169 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (181, 1), (18371, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p18371 .nil)))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p1609373669 : Nat.Prime 1609373669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4133, 1), (13907, 1)]) (.cons p2 (.cons p7 (.cons p4133 (.cons p13907 .nil)))) (by decide +kernel)
private theorem p3218747339 : Nat.Prime 3218747339 :=
  certified_prime (a:=2) (f:=[(2, 1), (1609373669, 1)]) (.cons p2 (.cons p1609373669 .nil)) (by decide +kernel)
private theorem row14182 : Covered 14182 14183 :=
  one (certified_pair (j:=14182) (d:=585) p3218746169 p3218747339 (by decide +kernel))
private theorem p94682353 : Nat.Prime 94682353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (23, 1), (139, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 (.cons p617 .nil))))) (by decide +kernel)
private theorem p3219200003 : Nat.Prime 3219200003 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (94682353, 1)]) (.cons p2 (.cons p17 (.cons p94682353 .nil))) (by decide +kernel)
private theorem p3219201281 : Nat.Prime 3219201281 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (37, 1), (101, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p101 (.cons p673 .nil))))) (by decide +kernel)
private theorem row14183 : Covered 14183 14184 :=
  one (certified_pair (j:=14183) (d:=639) p3219200003 p3219201281 (by decide +kernel))
private theorem p299447 : Nat.Prime 299447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p293 .nil)))) (by decide +kernel)
private theorem p16769033 : Nat.Prime 16769033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (299447, 1)]) (.cons p2 (.cons p7 (.cons p299447 .nil))) (by decide +kernel)
private theorem p3219654337 : Nat.Prime 3219654337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (16769033, 1)]) (.cons p2 (.cons p3 (.cons p16769033 .nil))) (by decide +kernel)
private theorem p3219654787 : Nat.Prime 3219654787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 2), (61, 2), (499, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p499 .nil))))) (by decide +kernel)
private theorem row14184 : Covered 14184 14185 :=
  one (certified_pair (j:=14184) (d:=225) p3219654337 p3219654787 (by decide +kernel))
private theorem p17500589 : Nat.Prime 17500589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (617, 1), (1013, 1)]) (.cons p2 (.cons p7 (.cons p617 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p1610054189 : Nat.Prime 1610054189 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (17500589, 1)]) (.cons p2 (.cons p23 (.cons p17500589 .nil))) (by decide +kernel)
private theorem p3220108379 : Nat.Prime 3220108379 :=
  certified_prime (a:=2) (f:=[(2, 1), (1610054189, 1)]) (.cons p2 (.cons p1610054189 .nil)) (by decide +kernel)
private theorem p103687 : Nat.Prime 103687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1571 .nil)))) (by decide +kernel)
private theorem p622123 : Nat.Prime 622123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103687, 1)]) (.cons p2 (.cons p3 (.cons p103687 .nil))) (by decide +kernel)
private theorem p3220108649 : Nat.Prime 3220108649 :=
  certified_prime (a:=3) (f:=[(2, 3), (647, 1), (622123, 1)]) (.cons p2 (.cons p647 (.cons p622123 .nil))) (by decide +kernel)
private theorem row14185 : Covered 14185 14186 :=
  one (certified_pair (j:=14185) (d:=135) p3220108379 p3220108649 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p575717 : Nat.Prime 575717 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (883, 1)]) (.cons p2 (.cons p163 (.cons p883 .nil))) (by decide +kernel)
private theorem p3220560899 : Nat.Prime 3220560899 :=
  certified_prime (a:=2) (f:=[(2, 1), (2797, 1), (575717, 1)]) (.cons p2 (.cons p2797 (.cons p575717 .nil))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p3220564097 : Nat.Prime 3220564097 :=
  certified_prime (a:=3) (f:=[(2, 7), (3469, 1), (7253, 1)]) (.cons p2 (.cons p3469 (.cons p7253 .nil))) (by decide +kernel)
private theorem row14186 : Covered 14186 14187 :=
  one (certified_pair (j:=14186) (d:=1599) p3220560899 p3220564097 (by decide +kernel))
private theorem p68161 : Nat.Prime 68161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p24401639 : Nat.Prime 24401639 :=
  certified_prime (a:=11) (f:=[(2, 1), (179, 1), (68161, 1)]) (.cons p2 (.cons p179 (.cons p68161 .nil))) (by decide +kernel)
private theorem p3221016349 : Nat.Prime 3221016349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (24401639, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p24401639 .nil)))) (by decide +kernel)
private theorem p3221016679 : Nat.Prime 3221016679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (1129, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1129 (.cons p1601 .nil))))) (by decide +kernel)
private theorem row14187 : Covered 14187 14188 :=
  one (certified_pair (j:=14187) (d:=165) p3221016349 p3221016679 (by decide +kernel))
private theorem p17897057 : Nat.Prime 17897057 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (167, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p167 (.cons p197 .nil)))) (by decide +kernel)
private theorem p322147027 : Nat.Prime 322147027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17897057, 1)]) (.cons p2 (.cons p3 (.cons p17897057 .nil))) (by decide +kernel)
private theorem p3221470271 : Nat.Prime 3221470271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (322147027, 1)]) (.cons p2 (.cons p5 (.cons p322147027 .nil))) (by decide +kernel)
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p63913 : Nat.Prime 63913 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p2663 .nil))) (by decide +kernel)
private theorem p3221470853 : Nat.Prime 3221470853 :=
  certified_prime (a:=2) (f:=[(2, 2), (12601, 1), (63913, 1)]) (.cons p2 (.cons p12601 (.cons p63913 .nil))) (by decide +kernel)
private theorem row14188 : Covered 14188 14189 :=
  one (certified_pair (j:=14188) (d:=291) p3221470271 p3221470853 (by decide +kernel))
private theorem p90473 : Nat.Prime 90473 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (263, 1)]) (.cons p2 (.cons p43 (.cons p263 .nil))) (by decide +kernel)
private theorem p3221924477 : Nat.Prime 3221924477 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (307, 1), (90473, 1)]) (.cons p2 (.cons p29 (.cons p307 (.cons p90473 .nil)))) (by decide +kernel)
private theorem p115068743 : Nat.Prime 115068743 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (1021, 1), (1523, 1)]) (.cons p2 (.cons p37 (.cons p1021 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p1610962403 : Nat.Prime 1610962403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (115068743, 1)]) (.cons p2 (.cons p7 (.cons p115068743 .nil))) (by decide +kernel)
private theorem p3221924807 : Nat.Prime 3221924807 :=
  certified_prime (a:=5) (f:=[(2, 1), (1610962403, 1)]) (.cons p2 (.cons p1610962403 .nil)) (by decide +kernel)
private theorem row14189 : Covered 14189 14190 :=
  one (certified_pair (j:=14189) (d:=165) p3221924477 p3221924807 (by decide +kernel))
private theorem p3222378721 : Nat.Prime 3222378721 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 3), (5, 1), (11, 1), (19, 1), (43, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p43 (.cons p83 .nil))))))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p3222378787 : Nat.Prime 3222378787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (5791, 1), (8431, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5791 (.cons p8431 .nil))))) (by decide +kernel)
private theorem row14190 : Covered 14190 14191 :=
  one (certified_pair (j:=14190) (d:=33) p3222378721 p3222378787 (by decide +kernel))
private theorem p1413523 : Nat.Prime 1413523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p42405691 : Nat.Prime 42405691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1413523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1413523 .nil)))) (by decide +kernel)
private theorem p3222832517 : Nat.Prime 3222832517 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (42405691, 1)]) (.cons p2 (.cons p19 (.cons p42405691 .nil))) (by decide +kernel)
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3222833279 : Nat.Prime 3222833279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (29, 1), (71, 1), (4861, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29 (.cons p71 (.cons p4861 .nil)))))) (by decide +kernel)
private theorem row14191 : Covered 14191 14192 :=
  one (certified_pair (j:=14191) (d:=381) p3222832517 p3222833279 (by decide +kernel))
private theorem p17517859 : Nat.Prime 17517859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (61, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 (.cons p2081 .nil))))) (by decide +kernel)
private theorem p3223286057 : Nat.Prime 3223286057 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (17517859, 1)]) (.cons p2 (.cons p23 (.cons p17517859 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p3223288091 : Nat.Prime 3223288091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (2953, 1), (9923, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2953 (.cons p9923 .nil))))) (by decide +kernel)
private theorem row14192 : Covered 14192 14193 :=
  one (certified_pair (j:=14192) (d:=1017) p3223286057 p3223288091 (by decide +kernel))
private theorem p88661 : Nat.Prime 88661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p177323 : Nat.Prime 177323 :=
  certified_prime (a:=2) (f:=[(2, 1), (88661, 1)]) (.cons p2 (.cons p88661 .nil)) (by decide +kernel)
private theorem p354647 : Nat.Prime 354647 :=
  certified_prime (a:=5) (f:=[(2, 1), (177323, 1)]) (.cons p2 (.cons p177323 .nil)) (by decide +kernel)
private theorem p3223741231 : Nat.Prime 3223741231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (101, 1), (354647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p354647 .nil))))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p3223741333 : Nat.Prime 3223741333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4153, 1), (9241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4153 (.cons p9241 .nil))))) (by decide +kernel)
private theorem row14193 : Covered 14193 14194 :=
  one (certified_pair (j:=14193) (d:=51) p3223741231 p3223741333 (by decide +kernel))
private theorem p12457 : Nat.Prime 12457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p3224195483 : Nat.Prime 3224195483 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (1019, 1), (12457, 1)]) (.cons p2 (.cons p127 (.cons p1019 (.cons p12457 .nil)))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p3224195561 : Nat.Prime 3224195561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2789, 1), (28901, 1)]) (.cons p2 (.cons p5 (.cons p2789 (.cons p28901 .nil)))) (by decide +kernel)
private theorem row14194 : Covered 14194 14195 :=
  one (certified_pair (j:=14194) (d:=39) p3224195483 p3224195561 (by decide +kernel))
private theorem p3224649377 : Nat.Prime 3224649377 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (97, 1), (157, 1), (509, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p157 (.cons p509 .nil))))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p322465021 : Nat.Prime 322465021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1229, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1229 (.cons p4373 .nil))))) (by decide +kernel)
private theorem p3224650211 : Nat.Prime 3224650211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (322465021, 1)]) (.cons p2 (.cons p5 (.cons p322465021 .nil))) (by decide +kernel)
private theorem row14195 : Covered 14195 14196 :=
  one (certified_pair (j:=14195) (d:=417) p3224649377 p3224650211 (by decide +kernel))
private theorem p38959 : Nat.Prime 38959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p151 .nil)))) (by decide +kernel)
private theorem p3225103939 : Nat.Prime 3225103939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (73, 1), (38959, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p38959 .nil))))) (by decide +kernel)
private theorem p12941 : Nat.Prime 12941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p647 .nil))) (by decide +kernel)
private theorem p3225104257 : Nat.Prime 3225104257 :=
  certified_prime (a:=23) (f:=[(2, 7), (3, 1), (11, 1), (59, 1), (12941, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p12941 .nil))))) (by decide +kernel)
private theorem row14196 : Covered 14196 14197 :=
  one (certified_pair (j:=14196) (d:=159) p3225103939 p3225104257 (by decide +kernel))
private theorem p14197 : Nat.Prime 14197 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p201597401 : Nat.Prime 201597401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (71, 1), (14197, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p14197 .nil)))) (by decide +kernel)
private theorem p1612779209 : Nat.Prime 1612779209 :=
  certified_prime (a:=3) (f:=[(2, 3), (201597401, 1)]) (.cons p2 (.cons p201597401 .nil)) (by decide +kernel)
private theorem p3225558419 : Nat.Prime 3225558419 :=
  certified_prime (a:=2) (f:=[(2, 1), (1612779209, 1)]) (.cons p2 (.cons p1612779209 .nil)) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p10831 : Nat.Prime 10831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3225558449 : Nat.Prime 3225558449 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (2659, 1), (10831, 1)]) (.cons p2 (.cons p7 (.cons p2659 (.cons p10831 .nil)))) (by decide +kernel)
private theorem row14197 : Covered 14197 14198 :=
  one (certified_pair (j:=14197) (d:=15) p3225558419 p3225558449 (by decide +kernel))
private theorem p5581337 : Nat.Prime 5581337 :=
  certified_prime (a:=3) (f:=[(2, 3), (367, 1), (1901, 1)]) (.cons p2 (.cons p367 (.cons p1901 .nil))) (by decide +kernel)
private theorem p3226012787 : Nat.Prime 3226012787 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (5581337, 1)]) (.cons p2 (.cons p17 (.cons p5581337 .nil))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p254257 : Nat.Prime 254257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p5297 .nil))) (by decide +kernel)
private theorem p3226012817 : Nat.Prime 3226012817 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (61, 1), (254257, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p254257 .nil)))) (by decide +kernel)
private theorem row14198 : Covered 14198 14199 :=
  one (certified_pair (j:=14198) (d:=15) p3226012787 p3226012817 (by decide +kernel))
private theorem p3226466911 : Nat.Prime 3226466911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (677, 1), (6907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p677 (.cons p6907 .nil)))))) (by decide +kernel)
private theorem p110647 : Nat.Prime 110647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p3319411 : Nat.Prime 3319411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (110647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p110647 .nil)))) (by decide +kernel)
private theorem p3226467493 : Nat.Prime 3226467493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (3319411, 1)]) (.cons p2 (.cons p3 (.cons p3319411 .nil))) (by decide +kernel)
private theorem row14199 : Covered 14199 14200 :=
  one (certified_pair (j:=14199) (d:=291) p3226466911 p3226467493 (by decide +kernel))
private theorem p182209 : Nat.Prime 182209 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3226921391 : Nat.Prime 3226921391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (23, 1), (182209, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p182209 .nil)))))) (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p111751 : Nat.Prime 111751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p3226921877 : Nat.Prime 3226921877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7219, 1), (111751, 1)]) (.cons p2 (.cons p7219 (.cons p111751 .nil))) (by decide +kernel)
private theorem row14200 : Covered 14200 14201 :=
  one (certified_pair (j:=14200) (d:=243) p3226921391 p3226921877 (by decide +kernel))
private theorem p20333 : Nat.Prime 20333 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3227375759 : Nat.Prime 3227375759 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (4177, 1), (20333, 1)]) (.cons p2 (.cons p19 (.cons p4177 (.cons p20333 .nil)))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p10079 : Nat.Prime 10079 :=
  certified_prime (a:=11) (f:=[(2, 1), (5039, 1)]) (.cons p2 (.cons p5039 .nil)) (by decide +kernel)
private theorem p806844109 : Nat.Prime 806844109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (953, 1), (10079, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p953 (.cons p10079 .nil))))) (by decide +kernel)
private theorem p3227376437 : Nat.Prime 3227376437 :=
  certified_prime (a:=2) (f:=[(2, 2), (806844109, 1)]) (.cons p2 (.cons p806844109 .nil)) (by decide +kernel)
private theorem row14201 : Covered 14201 14202 :=
  one (certified_pair (j:=14201) (d:=339) p3227375759 p3227376437 (by decide +kernel))
private theorem p18797 : Nat.Prime 18797 :=
  certified_prime (a:=3) (f:=[(2, 2), (37, 1), (127, 1)]) (.cons p2 (.cons p37 (.cons p127 .nil))) (by decide +kernel)
private theorem p338347 : Nat.Prime 338347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (18797, 1)]) (.cons p2 (.cons p3 (.cons p18797 .nil))) (by decide +kernel)
private theorem p3227830381 : Nat.Prime 3227830381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (53, 1), (338347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p338347 .nil))))) (by decide +kernel)
private theorem p3610549 : Nat.Prime 3610549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (101, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p331 .nil)))) (by decide +kernel)
private theorem p3227830807 : Nat.Prime 3227830807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (149, 1), (3610549, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p3610549 .nil)))) (by decide +kernel)
private theorem row14202 : Covered 14202 14203 :=
  one (certified_pair (j:=14202) (d:=213) p3227830381 p3227830807 (by decide +kernel))
private theorem p132437 : Nat.Prime 132437 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (293, 1)]) (.cons p2 (.cons p113 (.cons p293 .nil))) (by decide +kernel)
private theorem p5827229 : Nat.Prime 5827229 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (132437, 1)]) (.cons p2 (.cons p11 (.cons p132437 .nil))) (by decide +kernel)
private theorem p3228284867 : Nat.Prime 3228284867 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (5827229, 1)]) (.cons p2 (.cons p277 (.cons p5827229 .nil))) (by decide +kernel)
private theorem p62351 : Nat.Prime 62351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3228285377 : Nat.Prime 3228285377 :=
  certified_prime (a:=3) (f:=[(2, 6), (809, 1), (62351, 1)]) (.cons p2 (.cons p809 (.cons p62351 .nil))) (by decide +kernel)
private theorem row14203 : Covered 14203 14204 :=
  one (certified_pair (j:=14203) (d:=255) p3228284867 p3228285377 (by decide +kernel))
private theorem p890441 : Nat.Prime 890441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (113, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p197 .nil)))) (by decide +kernel)
private theorem p3228739067 : Nat.Prime 3228739067 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (37, 1), (890441, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p890441 .nil)))) (by decide +kernel)
private theorem p12379 : Nat.Prime 12379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p32603 : Nat.Prime 32603 :=
  certified_prime (a:=2) (f:=[(2, 1), (16301, 1)]) (.cons p2 (.cons p16301 .nil)) (by decide +kernel)
private theorem p3228740297 : Nat.Prime 3228740297 :=
  certified_prime (a:=3) (f:=[(2, 3), (12379, 1), (32603, 1)]) (.cons p2 (.cons p12379 (.cons p32603 .nil))) (by decide +kernel)
private theorem row14204 : Covered 14204 14205 :=
  one (certified_pair (j:=14204) (d:=615) p3228739067 p3228740297 (by decide +kernel))
private theorem p2491661 : Nat.Prime 2491661 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (19, 1), (79, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p79 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3229192657 : Nat.Prime 3229192657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (2491661, 1)]) (.cons p2 (.cons p3 (.cons p2491661 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p19937 : Nat.Prime 19937 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p89 .nil))) (by decide +kernel)
private theorem p3229195891 : Nat.Prime 3229195891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (5399, 1), (19937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5399 (.cons p19937 .nil))))) (by decide +kernel)
private theorem row14205 : Covered 14205 14206 :=
  one (certified_pair (j:=14205) (d:=1617) p3229192657 p3229195891 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p807412211 : Nat.Prime 807412211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1979, 1), (3709, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1979 (.cons p3709 .nil))))) (by decide +kernel)
private theorem p1614824423 : Nat.Prime 1614824423 :=
  certified_prime (a:=5) (f:=[(2, 1), (807412211, 1)]) (.cons p2 (.cons p807412211 .nil)) (by decide +kernel)
private theorem p3229648847 : Nat.Prime 3229648847 :=
  certified_prime (a:=5) (f:=[(2, 1), (1614824423, 1)]) (.cons p2 (.cons p1614824423 .nil)) (by decide +kernel)
private theorem p807412237 : Nat.Prime 807412237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (1279, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1279 (.cons p1697 .nil))))) (by decide +kernel)
private theorem p3229648949 : Nat.Prime 3229648949 :=
  certified_prime (a:=2) (f:=[(2, 2), (807412237, 1)]) (.cons p2 (.cons p807412237 .nil)) (by decide +kernel)
private theorem row14206 : Covered 14206 14207 :=
  one (certified_pair (j:=14206) (d:=51) p3229648847 p3229648949 (by decide +kernel))
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p52098443 : Nat.Prime 52098443 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (37, 1), (2207, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p37 (.cons p2207 .nil))))) (by decide +kernel)
private theorem p3230103467 : Nat.Prime 3230103467 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (52098443, 1)]) (.cons p2 (.cons p31 (.cons p52098443 .nil))) (by decide +kernel)
private theorem p187361 : Nat.Prime 187361 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (1171, 1)]) (.cons p2 (.cons p5 (.cons p1171 .nil))) (by decide +kernel)
private theorem p3230103641 : Nat.Prime 3230103641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (431, 1), (187361, 1)]) (.cons p2 (.cons p5 (.cons p431 (.cons p187361 .nil)))) (by decide +kernel)
private theorem row14207 : Covered 14207 14208 :=
  one (certified_pair (j:=14207) (d:=87) p3230103467 p3230103641 (by decide +kernel))
private theorem p19577 : Nat.Prime 19577 :=
  certified_prime (a:=3) (f:=[(2, 3), (2447, 1)]) (.cons p2 (.cons p2447 .nil)) (by decide +kernel)
private theorem p3230557387 : Nat.Prime 3230557387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (3929, 1), (19577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3929 (.cons p19577 .nil))))) (by decide +kernel)
private theorem p3230559097 : Nat.Prime 3230559097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (37, 1), (173, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p173 (.cons p1237 .nil)))))) (by decide +kernel)
private theorem row14208 : Covered 14208 14209 :=
  one (certified_pair (j:=14208) (d:=855) p3230557387 p3230559097 (by decide +kernel))
private theorem p3231012233 : Nat.Prime 3231012233 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (107, 1), (151, 1), (3571, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p151 (.cons p3571 .nil))))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p141649 : Nat.Prime 141649 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3231013691 : Nat.Prime 3231013691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2281, 1), (141649, 1)]) (.cons p2 (.cons p5 (.cons p2281 (.cons p141649 .nil)))) (by decide +kernel)
private theorem row14209 : Covered 14209 14210 :=
  one (certified_pair (j:=14209) (d:=729) p3231012233 p3231013691 (by decide +kernel))
private theorem p3527803 : Nat.Prime 3527803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p5297 .nil)))) (by decide +kernel)
private theorem p3231467549 : Nat.Prime 3231467549 :=
  certified_prime (a:=2) (f:=[(2, 2), (229, 1), (3527803, 1)]) (.cons p2 (.cons p229 (.cons p3527803 .nil))) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p14867 : Nat.Prime 14867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7433, 1)]) (.cons p2 (.cons p7433 .nil)) (by decide +kernel)
private theorem p89203 : Nat.Prime 89203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (14867, 1)]) (.cons p2 (.cons p3 (.cons p14867 .nil))) (by decide +kernel)
private theorem p3231467879 : Nat.Prime 3231467879 :=
  certified_prime (a:=17) (f:=[(2, 1), (59, 1), (307, 1), (89203, 1)]) (.cons p2 (.cons p59 (.cons p307 (.cons p89203 .nil)))) (by decide +kernel)
private theorem row14210 : Covered 14210 14211 :=
  one (certified_pair (j:=14210) (d:=165) p3231467549 p3231467879 (by decide +kernel))
private theorem p24061 : Nat.Prime 24061 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p401 .nil)))) (by decide +kernel)
private theorem p3231921643 : Nat.Prime 3231921643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (367, 1), (24061, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p367 (.cons p24061 .nil))))) (by decide +kernel)
private theorem p620569 : Nat.Prime 620569 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (13, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3231923353 : Nat.Prime 3231923353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (31, 1), (620569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p620569 .nil))))) (by decide +kernel)
private theorem row14211 : Covered 14211 14212 :=
  one (certified_pair (j:=14211) (d:=855) p3231921643 p3231923353 (by decide +kernel))
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p23813 : Nat.Prime 23813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5953, 1)]) (.cons p2 (.cons p5953 .nil)) (by decide +kernel)
private theorem p3232376621 : Nat.Prime 3232376621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (617, 1), (23813, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p617 (.cons p23813 .nil))))) (by decide +kernel)
private theorem p126989 : Nat.Prime 126989 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (599, 1)]) (.cons p2 (.cons p53 (.cons p599 .nil))) (by decide +kernel)
private theorem p3232378007 : Nat.Prime 3232378007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (89, 1), (126989, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p89 (.cons p126989 .nil))))) (by decide +kernel)
private theorem row14212 : Covered 14212 14213 :=
  one (certified_pair (j:=14212) (d:=693) p3232376621 p3232378007 (by decide +kernel))
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p46183303 : Nat.Prime 46183303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (41, 1), (5689, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p5689 .nil))))) (by decide +kernel)
private theorem p3232831211 : Nat.Prime 3232831211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (46183303, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p46183303 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p404104139 : Nat.Prime 404104139 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (1667, 1), (1987, 1)]) (.cons p2 (.cons p61 (.cons p1667 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p3232833113 : Nat.Prime 3232833113 :=
  certified_prime (a:=3) (f:=[(2, 3), (404104139, 1)]) (.cons p2 (.cons p404104139 .nil)) (by decide +kernel)
private theorem row14213 : Covered 14213 14214 :=
  one (certified_pair (j:=14213) (d:=951) p3232831211 p3232833113 (by decide +kernel))
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p43783 : Nat.Prime 43783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7297, 1)]) (.cons p2 (.cons p3 (.cons p7297 .nil))) (by decide +kernel)
private theorem p269440583 : Nat.Prime 269440583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (181, 1), (43783, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p43783 .nil)))) (by decide +kernel)
private theorem p3233286997 : Nat.Prime 3233286997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (269440583, 1)]) (.cons p2 (.cons p3 (.cons p269440583 .nil))) (by decide +kernel)
private theorem p31698893 : Nat.Prime 31698893 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (43783, 1)]) (.cons p2 (.cons p181 (.cons p43783 .nil))) (by decide +kernel)
private theorem p3233287087 : Nat.Prime 3233287087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31698893, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31698893 .nil)))) (by decide +kernel)
private theorem row14214 : Covered 14214 14215 :=
  one (certified_pair (j:=14214) (d:=45) p3233286997 p3233287087 (by decide +kernel))
private theorem p15391 : Nat.Prime 15391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3233741447 : Nat.Prime 3233741447 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (8081, 1), (15391, 1)]) (.cons p2 (.cons p13 (.cons p8081 (.cons p15391 .nil)))) (by decide +kernel)
private theorem p9871 : Nat.Prime 9871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1243747 : Nat.Prime 1243747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (9871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9871 .nil)))) (by decide +kernel)
private theorem p12437471 : Nat.Prime 12437471 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1243747, 1)]) (.cons p2 (.cons p5 (.cons p1243747 .nil))) (by decide +kernel)
private theorem p3233742461 : Nat.Prime 3233742461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (12437471, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p12437471 .nil)))) (by decide +kernel)
private theorem row14215 : Covered 14215 14216 :=
  one (certified_pair (j:=14215) (d:=507) p3233741447 p3233742461 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p158663 : Nat.Prime 158663 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (1619, 1)]) (.cons p2 (.cons p7 (.cons p1619 .nil))) (by decide +kernel)
private theorem p317327 : Nat.Prime 317327 :=
  certified_prime (a:=5) (f:=[(2, 1), (158663, 1)]) (.cons p2 (.cons p158663 .nil)) (by decide +kernel)
private theorem p1617098393 : Nat.Prime 1617098393 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (13, 1), (317327, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p317327 .nil)))) (by decide +kernel)
private theorem p3234196787 : Nat.Prime 3234196787 :=
  certified_prime (a:=2) (f:=[(2, 1), (1617098393, 1)]) (.cons p2 (.cons p1617098393 .nil)) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p20641 : Nat.Prime 20641 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3234197009 : Nat.Prime 3234197009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1399, 1), (20641, 1)]) (.cons p2 (.cons p7 (.cons p1399 (.cons p20641 .nil)))) (by decide +kernel)
private theorem row14216 : Covered 14216 14217 :=
  one (certified_pair (j:=14216) (d:=111) p3234196787 p3234197009 (by decide +kernel))
private theorem p352589 : Nat.Prime 352589 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (487, 1)]) (.cons p2 (.cons p181 (.cons p487 .nil))) (by decide +kernel)
private theorem p3234651487 : Nat.Prime 3234651487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (139, 1), (352589, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p352589 .nil))))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p76253 : Nat.Prime 76253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1733, 1)]) (.cons p2 (.cons p11 (.cons p1733 .nil))) (by decide +kernel)
private theorem p3234652261 : Nat.Prime 3234652261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (101, 1), (76253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 (.cons p76253 .nil)))))) (by decide +kernel)
private theorem row14217 : Covered 14217 14218 :=
  one (certified_pair (j:=14217) (d:=387) p3234651487 p3234652261 (by decide +kernel))
private theorem p1676221 : Nat.Prime 1676221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p3235106531 : Nat.Prime 3235106531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1), (1676221, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p1676221 .nil)))) (by decide +kernel)
private theorem p14442443 : Nat.Prime 14442443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 2), (467, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p467 .nil)))) (by decide +kernel)
private theorem p3235107233 : Nat.Prime 3235107233 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (14442443, 1)]) (.cons p2 (.cons p7 (.cons p14442443 .nil))) (by decide +kernel)
private theorem row14218 : Covered 14218 14219 :=
  one (certified_pair (j:=14218) (d:=351) p3235106531 p3235107233 (by decide +kernel))
private theorem p34217 : Nat.Prime 34217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2053021 : Nat.Prime 2053021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (34217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p34217 .nil)))) (by decide +kernel)
private theorem p3235561097 : Nat.Prime 3235561097 :=
  certified_prime (a:=3) (f:=[(2, 3), (197, 1), (2053021, 1)]) (.cons p2 (.cons p197 (.cons p2053021 .nil))) (by decide +kernel)
private theorem p124444721 : Nat.Prime 124444721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (23, 1), (47, 1), (1439, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p1439 .nil))))) (by decide +kernel)
private theorem p3235562747 : Nat.Prime 3235562747 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (124444721, 1)]) (.cons p2 (.cons p13 (.cons p124444721 .nil))) (by decide +kernel)
private theorem row14219 : Covered 14219 14220 :=
  one (certified_pair (j:=14219) (d:=825) p3235561097 p3235562747 (by decide +kernel))
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p126131 : Nat.Prime 126131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12613, 1)]) (.cons p2 (.cons p5 (.cons p12613 .nil))) (by decide +kernel)
private theorem p3236016937 : Nat.Prime 3236016937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1069, 1), (126131, 1)]) (.cons p2 (.cons p3 (.cons p1069 (.cons p126131 .nil)))) (by decide +kernel)
private theorem p9601 : Nat.Prime 9601 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3236017051 : Nat.Prime 3236017051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (107, 1), (9601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p107 (.cons p9601 .nil)))))) (by decide +kernel)
private theorem row14220 : Covered 14220 14221 :=
  one (certified_pair (j:=14220) (d:=57) p3236016937 p3236017051 (by decide +kernel))
private theorem p9697 : Nat.Prime 9697 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p2889707 : Nat.Prime 2889707 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (9697, 1)]) (.cons p2 (.cons p149 (.cons p9697 .nil))) (by decide +kernel)
private theorem p57794141 : Nat.Prime 57794141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2889707, 1)]) (.cons p2 (.cons p5 (.cons p2889707 .nil))) (by decide +kernel)
private theorem p3236471897 : Nat.Prime 3236471897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (57794141, 1)]) (.cons p2 (.cons p7 (.cons p57794141 .nil))) (by decide +kernel)
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p58687 : Nat.Prime 58687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (9781, 1)]) (.cons p2 (.cons p3 (.cons p9781 .nil))) (by decide +kernel)
private theorem p1995359 : Nat.Prime 1995359 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (58687, 1)]) (.cons p2 (.cons p17 (.cons p58687 .nil))) (by decide +kernel)
private theorem p3236472299 : Nat.Prime 3236472299 :=
  certified_prime (a:=2) (f:=[(2, 1), (811, 1), (1995359, 1)]) (.cons p2 (.cons p811 (.cons p1995359 .nil))) (by decide +kernel)
private theorem row14221 : Covered 14221 14222 :=
  one (certified_pair (j:=14221) (d:=201) p3236471897 p3236472299 (by decide +kernel))
private theorem p7517 : Nat.Prime 7517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1879, 1)]) (.cons p2 (.cons p1879 .nil)) (by decide +kernel)
private theorem p195443 : Nat.Prime 195443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (7517, 1)]) (.cons p2 (.cons p13 (.cons p7517 .nil))) (by decide +kernel)
private theorem p3236926967 : Nat.Prime 3236926967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (13, 2), (195443, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p195443 .nil)))) (by decide +kernel)
private theorem p76163 : Nat.Prime 76163 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (337, 1)]) (.cons p2 (.cons p113 (.cons p337 .nil))) (by decide +kernel)
private theorem p3236927501 : Nat.Prime 3236927501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 4), (17, 1), (76163, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p76163 .nil)))) (by decide +kernel)
private theorem row14222 : Covered 14222 14223 :=
  one (certified_pair (j:=14222) (d:=267) p3236926967 p3236927501 (by decide +kernel))
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p19259 : Nat.Prime 19259 :=
  certified_prime (a:=2) (f:=[(2, 1), (9629, 1)]) (.cons p2 (.cons p9629 .nil)) (by decide +kernel)
private theorem p154073 : Nat.Prime 154073 :=
  certified_prime (a:=3) (f:=[(2, 3), (19259, 1)]) (.cons p2 (.cons p19259 .nil)) (by decide +kernel)
private theorem p3237381877 : Nat.Prime 3237381877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (103, 1), (154073, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 (.cons p154073 .nil))))) (by decide +kernel)
private theorem p6201883 : Nat.Prime 6201883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (109, 2)]) (.cons p2 (.cons p3 (.cons p29 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3237382927 : Nat.Prime 3237382927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (6201883, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p6201883 .nil)))) (by decide +kernel)
private theorem row14223 : Covered 14223 14224 :=
  one (certified_pair (j:=14223) (d:=525) p3237381877 p3237382927 (by decide +kernel))
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p3237837467 : Nat.Prime 3237837467 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (6359, 1), (11069, 1)]) (.cons p2 (.cons p23 (.cons p6359 (.cons p11069 .nil)))) (by decide +kernel)
private theorem p36341 : Nat.Prime 36341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3237837737 : Nat.Prime 3237837737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (37, 1), (43, 1), (36341, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 (.cons p36341 .nil))))) (by decide +kernel)
private theorem row14224 : Covered 14224 14225 :=
  one (certified_pair (j:=14224) (d:=135) p3237837467 p3237837737 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p3238292699 : Nat.Prime 3238292699 :=
  certified_prime (a:=2) (f:=[(2, 1), (197, 1), (1499, 1), (5483, 1)]) (.cons p2 (.cons p197 (.cons p1499 (.cons p5483 .nil)))) (by decide +kernel)
private theorem p21673 : Nat.Prime 21673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3238292969 : Nat.Prime 3238292969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (983, 1), (21673, 1)]) (.cons p2 (.cons p19 (.cons p983 (.cons p21673 .nil)))) (by decide +kernel)
private theorem row14225 : Covered 14225 14226 :=
  one (certified_pair (j:=14225) (d:=135) p3238292699 p3238292969 (by decide +kernel))
private theorem p470201 : Nat.Prime 470201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (2351, 1)]) (.cons p2 (.cons p5 (.cons p2351 .nil))) (by decide +kernel)
private theorem p940403 : Nat.Prime 940403 :=
  certified_prime (a:=2) (f:=[(2, 1), (470201, 1)]) (.cons p2 (.cons p470201 .nil)) (by decide +kernel)
private theorem p3238747933 : Nat.Prime 3238747933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (940403, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p940403 .nil))))) (by decide +kernel)
private theorem p12241 : Nat.Prime 12241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p3238748263 : Nat.Prime 3238748263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (12241, 1), (14699, 1)]) (.cons p2 (.cons p3 (.cons p12241 (.cons p14699 .nil)))) (by decide +kernel)
private theorem row14226 : Covered 14226 14227 :=
  one (certified_pair (j:=14226) (d:=165) p3238747933 p3238748263 (by decide +kernel))
private theorem p3239202839 : Nat.Prime 3239202839 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (197, 1), (271, 1), (1319, 1)]) (.cons p2 (.cons p23 (.cons p197 (.cons p271 (.cons p1319 .nil))))) (by decide +kernel)
private theorem p20533 : Nat.Prime 20533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p39439 : Nat.Prime 39439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p3239203949 : Nat.Prime 3239203949 :=
  certified_prime (a:=2) (f:=[(2, 2), (20533, 1), (39439, 1)]) (.cons p2 (.cons p20533 (.cons p39439 .nil))) (by decide +kernel)
private theorem row14227 : Covered 14227 14228 :=
  one (certified_pair (j:=14227) (d:=555) p3239202839 p3239203949 (by decide +kernel))
private theorem p144731 : Nat.Prime 144731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p353 .nil)))) (by decide +kernel)
private theorem p404957339 : Nat.Prime 404957339 :=
  certified_prime (a:=2) (f:=[(2, 1), (1399, 1), (144731, 1)]) (.cons p2 (.cons p1399 (.cons p144731 .nil))) (by decide +kernel)
private theorem p3239658713 : Nat.Prime 3239658713 :=
  certified_prime (a:=3) (f:=[(2, 3), (404957339, 1)]) (.cons p2 (.cons p404957339 .nil)) (by decide +kernel)
private theorem p3239658731 : Nat.Prime 3239658731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (29, 1), (59, 1), (2459, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p59 (.cons p2459 .nil))))))) (by decide +kernel)
private theorem row14228 : Covered 14228 14229 :=
  one (certified_pair (j:=14228) (d:=9) p3239658713 p3239658731 (by decide +kernel))
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p3240113677 : Nat.Prime 3240113677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (853, 1), (10211, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p853 (.cons p10211 .nil))))) (by decide +kernel)
private theorem p192383 : Nat.Prime 192383 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (2237, 1)]) (.cons p2 (.cons p43 (.cons p2237 .nil))) (by decide +kernel)
private theorem p3240114487 : Nat.Prime 3240114487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (401, 1), (192383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 (.cons p192383 .nil))))) (by decide +kernel)
private theorem row14229 : Covered 14229 14230 :=
  one (certified_pair (j:=14229) (d:=405) p3240113677 p3240114487 (by decide +kernel))
private theorem p219313 : Nat.Prime 219313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1523, 1)]) (.cons p2 (.cons p3 (.cons p1523 .nil))) (by decide +kernel)
private theorem p3240568889 : Nat.Prime 3240568889 :=
  certified_prime (a:=3) (f:=[(2, 3), (1847, 1), (219313, 1)]) (.cons p2 (.cons p1847 (.cons p219313 .nil))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p20393 : Nat.Prime 20393 :=
  certified_prime (a:=3) (f:=[(2, 3), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p3240570059 : Nat.Prime 3240570059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (233, 1), (20393, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p233 (.cons p20393 .nil))))) (by decide +kernel)
private theorem row14230 : Covered 14230 14231 :=
  one (certified_pair (j:=14230) (d:=585) p3240568889 p3240570059 (by decide +kernel))
private theorem p77101 : Nat.Prime 77101 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 .nil)))) (by decide +kernel)
private theorem p462607 : Nat.Prime 462607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (77101, 1)]) (.cons p2 (.cons p3 (.cons p77101 .nil))) (by decide +kernel)
private theorem p3241024643 : Nat.Prime 3241024643 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (113, 1), (462607, 1)]) (.cons p2 (.cons p31 (.cons p113 (.cons p462607 .nil)))) (by decide +kernel)
private theorem p873121 : Nat.Prime 873121 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p3241025153 : Nat.Prime 3241025153 :=
  certified_prime (a:=3) (f:=[(2, 7), (29, 1), (873121, 1)]) (.cons p2 (.cons p29 (.cons p873121 .nil))) (by decide +kernel)
private theorem row14231 : Covered 14231 14232 :=
  one (certified_pair (j:=14231) (d:=255) p3241024643 p3241025153 (by decide +kernel))
private theorem p18617 : Nat.Prime 18617 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (179, 1)]) (.cons p2 (.cons p13 (.cons p179 .nil))) (by decide +kernel)
private theorem p3241480339 : Nat.Prime 3241480339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (569, 1), (18617, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p569 (.cons p18617 .nil))))) (by decide +kernel)
private theorem p3241480369 : Nat.Prime 3241480369 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (67, 1), (109, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p109 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem row14232 : Covered 14232 14233 :=
  one (certified_pair (j:=14232) (d:=15) p3241480339 p3241480369 (by decide +kernel))
private theorem p130261 : Nat.Prime 130261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p167 .nil))))) (by decide +kernel)
private theorem p810483943 : Nat.Prime 810483943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (61, 1), (130261, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p130261 .nil))))) (by decide +kernel)
private theorem p3241935773 : Nat.Prime 3241935773 :=
  certified_prime (a:=2) (f:=[(2, 2), (810483943, 1)]) (.cons p2 (.cons p810483943 .nil)) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p29021 : Nat.Prime 29021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p1451 .nil))) (by decide +kernel)
private theorem p3241935911 : Nat.Prime 3241935911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11171, 1), (29021, 1)]) (.cons p2 (.cons p5 (.cons p11171 (.cons p29021 .nil)))) (by decide +kernel)
private theorem row14233 : Covered 14233 14234 :=
  one (certified_pair (j:=14233) (d:=69) p3241935773 p3241935911 (by decide +kernel))
private theorem p33029 : Nat.Prime 33029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (359, 1)]) (.cons p2 (.cons p23 (.cons p359 .nil))) (by decide +kernel)
private theorem p3242390873 : Nat.Prime 3242390873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1753, 1), (33029, 1)]) (.cons p2 (.cons p7 (.cons p1753 (.cons p33029 .nil)))) (by decide +kernel)
private theorem p64847837 : Nat.Prime 64847837 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (643, 1), (1327, 1)]) (.cons p2 (.cons p19 (.cons p643 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p3242391851 : Nat.Prime 3242391851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (64847837, 1)]) (.cons p2 (.cons p5 (.cons p64847837 .nil))) (by decide +kernel)
private theorem row14234 : Covered 14234 14235 :=
  one (certified_pair (j:=14234) (d:=489) p3242390873 p3242391851 (by decide +kernel))
private theorem p6829 : Nat.Prime 6829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p10393739 : Nat.Prime 10393739 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1), (6829, 1)]) (.cons p2 (.cons p761 (.cons p6829 .nil))) (by decide +kernel)
private theorem p3242846569 : Nat.Prime 3242846569 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (10393739, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10393739 .nil)))) (by decide +kernel)
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3242847259 : Nat.Prime 3242847259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (1019, 1), (8419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1019 (.cons p8419 .nil))))) (by decide +kernel)
private theorem row14235 : Covered 14235 14236 :=
  one (certified_pair (j:=14235) (d:=345) p3242846569 p3242847259 (by decide +kernel))
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p67843 : Nat.Prime 67843 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (3769, 1)]) (.cons p2 (.cons p3 (.cons p3769 .nil))) (by decide +kernel)
private theorem p3243302459 : Nat.Prime 3243302459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (53, 1), (67843, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p53 (.cons p67843 .nil))))) (by decide +kernel)
private theorem p26203 : Nat.Prime 26203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p397 .nil)))) (by decide +kernel)
private theorem p405412817 : Nat.Prime 405412817 :=
  certified_prime (a:=3) (f:=[(2, 4), (967, 1), (26203, 1)]) (.cons p2 (.cons p967 (.cons p26203 .nil))) (by decide +kernel)
private theorem p3243302537 : Nat.Prime 3243302537 :=
  certified_prime (a:=3) (f:=[(2, 3), (405412817, 1)]) (.cons p2 (.cons p405412817 .nil)) (by decide +kernel)
private theorem row14236 : Covered 14236 14237 :=
  one (certified_pair (j:=14236) (d:=39) p3243302459 p3243302537 (by decide +kernel))
private theorem p19540711 : Nat.Prime 19540711 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 3), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p211 .nil))))) (by decide +kernel)
private theorem p3243758027 : Nat.Prime 3243758027 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (19540711, 1)]) (.cons p2 (.cons p83 (.cons p19540711 .nil))) (by decide +kernel)
private theorem p16218791 : Nat.Prime 16218791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (223, 1), (1039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p223 (.cons p1039 .nil))))) (by decide +kernel)
private theorem p3243758201 : Nat.Prime 3243758201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (16218791, 1)]) (.cons p2 (.cons p5 (.cons p16218791 .nil))) (by decide +kernel)
private theorem row14237 : Covered 14237 14238 :=
  one (certified_pair (j:=14237) (d:=87) p3243758027 p3243758201 (by decide +kernel))
private theorem p13457 : Nat.Prime 13457 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 2)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p108140453 : Nat.Prime 108140453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (41, 1), (13457, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p13457 .nil)))) (by decide +kernel)
private theorem p3244213591 : Nat.Prime 3244213591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (108140453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p108140453 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p6758779 : Nat.Prime 6758779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (73, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p270351161 : Nat.Prime 270351161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6758779, 1)]) (.cons p2 (.cons p5 (.cons p6758779 .nil))) (by decide +kernel)
private theorem p3244213933 : Nat.Prime 3244213933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (270351161, 1)]) (.cons p2 (.cons p3 (.cons p270351161 .nil))) (by decide +kernel)
private theorem row14238 : Covered 14238 14239 :=
  one (certified_pair (j:=14238) (d:=171) p3244213591 p3244213933 (by decide +kernel))
private theorem p231762059 : Nat.Prime 231762059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (61, 1), (373, 1), (463, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p373 (.cons p463 .nil))))) (by decide +kernel)
private theorem p3244668827 : Nat.Prime 3244668827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (231762059, 1)]) (.cons p2 (.cons p7 (.cons p231762059 .nil))) (by decide +kernel)
private theorem p159553 : Nat.Prime 159553 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p13083347 : Nat.Prime 13083347 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (159553, 1)]) (.cons p2 (.cons p41 (.cons p159553 .nil))) (by decide +kernel)
private theorem p3244670057 : Nat.Prime 3244670057 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (13083347, 1)]) (.cons p2 (.cons p31 (.cons p13083347 .nil))) (by decide +kernel)
private theorem row14239 : Covered 14239 14240 :=
  one (certified_pair (j:=14239) (d:=615) p3244668827 p3244670057 (by decide +kernel))
private theorem p292459 : Nat.Prime 292459 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (79, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p617 .nil)))) (by decide +kernel)
private theorem p1622562533 : Nat.Prime 1622562533 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (73, 1), (292459, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p292459 .nil)))) (by decide +kernel)
private theorem p3245125067 : Nat.Prime 3245125067 :=
  certified_prime (a:=2) (f:=[(2, 1), (1622562533, 1)]) (.cons p2 (.cons p1622562533 .nil)) (by decide +kernel)
private theorem p3245125241 : Nat.Prime 3245125241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (17, 1), (673, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p673 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem row14240 : Covered 14240 14241 :=
  one (certified_pair (j:=14240) (d:=87) p3245125067 p3245125241 (by decide +kernel))
private theorem p1750583 : Nat.Prime 1750583 :=
  certified_prime (a:=5) (f:=[(2, 1), (419, 1), (2089, 1)]) (.cons p2 (.cons p419 (.cons p2089 .nil))) (by decide +kernel)
private theorem p3245580883 : Nat.Prime 3245580883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (103, 1), (1750583, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1750583 .nil)))) (by decide +kernel)
private theorem p508393 : Nat.Prime 508393 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (23, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p307 .nil)))) (by decide +kernel)
private theorem p3245580913 : Nat.Prime 3245580913 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (508393, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p508393 .nil))))) (by decide +kernel)
private theorem row14241 : Covered 14241 14242 :=
  one (certified_pair (j:=14241) (d:=15) p3245580883 p3245580913 (by decide +kernel))
private theorem p20431 : Nat.Prime 20431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3246036419 : Nat.Prime 3246036419 :=
  certified_prime (a:=6) (f:=[(2, 1), (19, 1), (37, 1), (113, 1), (20431, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p113 (.cons p20431 .nil))))) (by decide +kernel)
private theorem p1207603 : Nat.Prime 1207603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p107 .nil))))) (by decide +kernel)
private theorem p50719327 : Nat.Prime 50719327 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (1207603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1207603 .nil)))) (by decide +kernel)
private theorem p3246036929 : Nat.Prime 3246036929 :=
  certified_prime (a:=3) (f:=[(2, 6), (50719327, 1)]) (.cons p2 (.cons p50719327 .nil)) (by decide +kernel)
private theorem row14242 : Covered 14242 14243 :=
  one (certified_pair (j:=14242) (d:=255) p3246036419 p3246036929 (by decide +kernel))
private theorem p116579 : Nat.Prime 116579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (757, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p757 .nil)))) (by decide +kernel)
private theorem p3246491993 : Nat.Prime 3246491993 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 2), (116579, 1)]) (.cons p2 (.cons p59 (.cons p116579 .nil))) (by decide +kernel)
private theorem p95233 : Nat.Prime 95233 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p3246492971 : Nat.Prime 3246492971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (487, 1), (95233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p487 (.cons p95233 .nil))))) (by decide +kernel)
private theorem row14243 : Covered 14243 14244 :=
  one (certified_pair (j:=14243) (d:=489) p3246491993 p3246492971 (by decide +kernel))
private theorem p24733 : Nat.Prime 24733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p3246948241 : Nat.Prime 3246948241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (547, 1), (24733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p547 (.cons p24733 .nil))))) (by decide +kernel)
private theorem p18660623 : Nat.Prime 18660623 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (311, 1), (1579, 1)]) (.cons p2 (.cons p19 (.cons p311 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p3246948403 : Nat.Prime 3246948403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (18660623, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p18660623 .nil)))) (by decide +kernel)
private theorem row14244 : Covered 14244 14245 :=
  one (certified_pair (j:=14244) (d:=81) p3246948241 p3246948403 (by decide +kernel))
private theorem p16007 : Nat.Prime 16007 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (151, 1)]) (.cons p2 (.cons p53 (.cons p151 .nil))) (by decide +kernel)
private theorem p3247404119 : Nat.Prime 3247404119 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (43, 1), (337, 1), (16007, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p337 (.cons p16007 .nil))))) (by decide +kernel)
private theorem p1442009 : Nat.Prime 1442009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (23, 1), (461, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p461 .nil)))) (by decide +kernel)
private theorem p3247404269 : Nat.Prime 3247404269 :=
  certified_prime (a:=2) (f:=[(2, 2), (563, 1), (1442009, 1)]) (.cons p2 (.cons p563 (.cons p1442009 .nil))) (by decide +kernel)
private theorem row14245 : Covered 14245 14246 :=
  one (certified_pair (j:=14245) (d:=75) p3247404119 p3247404269 (by decide +kernel))
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p837509 : Nat.Prime 837509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (4273, 1)]) (.cons p2 (.cons p7 (.cons p4273 .nil))) (by decide +kernel)
private theorem p3247859903 : Nat.Prime 3247859903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (277, 1), (837509, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p837509 .nil)))) (by decide +kernel)
private theorem p16915939 : Nat.Prime 16915939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (137, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 (.cons p1583 .nil))))) (by decide +kernel)
private theorem p811965073 : Nat.Prime 811965073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (16915939, 1)]) (.cons p2 (.cons p3 (.cons p16915939 .nil))) (by decide +kernel)
private theorem p3247860293 : Nat.Prime 3247860293 :=
  certified_prime (a:=2) (f:=[(2, 2), (811965073, 1)]) (.cons p2 (.cons p811965073 .nil)) (by decide +kernel)
private theorem row14246 : Covered 14246 14247 :=
  one (certified_pair (j:=14246) (d:=195) p3247859903 p3247860293 (by decide +kernel))
private theorem p78439 : Nat.Prime 78439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p769 .nil)))) (by decide +kernel)
private theorem p3248315869 : Nat.Prime 3248315869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (29, 1), (78439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 (.cons p78439 .nil)))))) (by decide +kernel)
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p292483 : Nat.Prime 292483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (16249, 1)]) (.cons p2 (.cons p3 (.cons p16249 .nil))) (by decide +kernel)
private theorem p3248316199 : Nat.Prime 3248316199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (617, 1), (292483, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p292483 .nil)))) (by decide +kernel)
private theorem row14247 : Covered 14247 14248 :=
  one (certified_pair (j:=14247) (d:=165) p3248315869 p3248316199 (by decide +kernel))
private theorem p14737 : Nat.Prime 14737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p3248771651 : Nat.Prime 3248771651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (4409, 1), (14737, 1)]) (.cons p2 (.cons p5 (.cons p4409 (.cons p14737 .nil)))) (by decide +kernel)
private theorem p3248772353 : Nat.Prime 3248772353 :=
  certified_prime (a:=5) (f:=[(2, 8), (7, 1), (17, 1), (47, 1), (2269, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p47 (.cons p2269 .nil))))) (by decide +kernel)
private theorem row14248 : Covered 14248 14249 :=
  one (certified_pair (j:=14248) (d:=351) p3248771651 p3248772353 (by decide +kernel))
private theorem p22003 : Nat.Prime 22003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p5544757 : Nat.Prime 5544757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (22003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22003 .nil)))) (by decide +kernel)
private theorem p3249227603 : Nat.Prime 3249227603 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1), (5544757, 1)]) (.cons p2 (.cons p293 (.cons p5544757 .nil))) (by decide +kernel)
private theorem p3249228401 : Nat.Prime 3249228401 :=
  certified_prime (a:=14) (f:=[(2, 4), (5, 2), (11, 1), (23, 1), (97, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p97 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row14249 : Covered 14249 14250 :=
  one (certified_pair (j:=14249) (d:=399) p3249227603 p3249228401 (by decide +kernel))
private theorem p10415653 : Nat.Prime 10415653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (179, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 (.cons p373 .nil))))) (by decide +kernel)
private theorem p3249683737 : Nat.Prime 3249683737 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (10415653, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10415653 .nil)))) (by decide +kernel)
private theorem p3249684331 : Nat.Prime 3249684331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (227, 1), (439, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 (.cons p439 (.cons p1087 .nil)))))) (by decide +kernel)
private theorem row14250 : Covered 14250 14251 :=
  one (certified_pair (j:=14250) (d:=297) p3249683737 p3249684331 (by decide +kernel))
private theorem p1163257 : Nat.Prime 1163257 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (19, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2551 .nil)))) (by decide +kernel)
private theorem p3250140059 : Nat.Prime 3250140059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (127, 1), (1163257, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p1163257 .nil)))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3250140137 : Nat.Prime 3250140137 :=
  certified_prime (a:=3) (f:=[(2, 3), (317, 1), (757, 1), (1693, 1)]) (.cons p2 (.cons p317 (.cons p757 (.cons p1693 .nil)))) (by decide +kernel)
private theorem row14251 : Covered 14251 14252 :=
  one (certified_pair (j:=14251) (d:=39) p3250140059 p3250140137 (by decide +kernel))
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3250596077 : Nat.Prime 3250596077 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (37, 1), (12703, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p37 (.cons p12703 .nil)))))) (by decide +kernel)
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p23567 : Nat.Prime 23567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11783, 1)]) (.cons p2 (.cons p11783 .nil)) (by decide +kernel)
private theorem p3250596311 : Nat.Prime 3250596311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (1061, 1), (23567, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1061 (.cons p23567 .nil))))) (by decide +kernel)
private theorem row14252 : Covered 14252 14253 :=
  one (certified_pair (j:=14252) (d:=117) p3250596077 p3250596311 (by decide +kernel))
private theorem p3251052067 : Nat.Prime 3251052067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (83, 1), (157, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p83 (.cons p157 (.cons p967 .nil)))))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p3251052577 : Nat.Prime 3251052577 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (23, 1), (193, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p193 (.cons p2543 .nil))))) (by decide +kernel)
private theorem row14253 : Covered 14253 14254 :=
  one (certified_pair (j:=14253) (d:=255) p3251052067 p3251052577 (by decide +kernel))
private theorem p109663 : Nat.Prime 109663 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 2), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p3251507951 : Nat.Prime 3251507951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (593, 1), (109663, 1)]) (.cons p2 (.cons p5 (.cons p593 (.cons p109663 .nil)))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p3251509013 : Nat.Prime 3251509013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3511, 1), (13619, 1)]) (.cons p2 (.cons p17 (.cons p3511 (.cons p13619 .nil)))) (by decide +kernel)
private theorem row14254 : Covered 14254 14255 :=
  one (certified_pair (j:=14254) (d:=531) p3251507951 p3251509013 (by decide +kernel))
private theorem p234089 : Nat.Prime 234089 :=
  certified_prime (a:=6) (f:=[(2, 3), (29, 1), (1009, 1)]) (.cons p2 (.cons p29 (.cons p1009 .nil))) (by decide +kernel)
private theorem p3251964389 : Nat.Prime 3251964389 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (151, 1), (234089, 1)]) (.cons p2 (.cons p23 (.cons p151 (.cons p234089 .nil)))) (by decide +kernel)
private theorem p825791 : Nat.Prime 825791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p251 .nil))))) (by decide +kernel)
private theorem p3251964959 : Nat.Prime 3251964959 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (179, 1), (825791, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p825791 .nil)))) (by decide +kernel)
private theorem row14255 : Covered 14255 14256 :=
  one (certified_pair (j:=14255) (d:=285) p3251964389 p3251964959 (by decide +kernel))
private theorem p135517537 : Nat.Prime 135517537 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (7, 2), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p97 .nil))))) (by decide +kernel)
private theorem p3252420889 : Nat.Prime 3252420889 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (135517537, 1)]) (.cons p2 (.cons p3 (.cons p135517537 .nil))) (by decide +kernel)
private theorem p3252420907 : Nat.Prime 3252420907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (103, 1), (577, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p577 (.cons p1303 .nil)))))) (by decide +kernel)
private theorem row14256 : Covered 14256 14257 :=
  one (certified_pair (j:=14256) (d:=9) p3252420889 p3252420907 (by decide +kernel))
private theorem p22067 : Nat.Prime 22067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p132403 : Nat.Prime 132403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (22067, 1)]) (.cons p2 (.cons p3 (.cons p22067 .nil))) (by decide +kernel)
private theorem p21978899 : Nat.Prime 21978899 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (132403, 1)]) (.cons p2 (.cons p83 (.cons p132403 .nil))) (by decide +kernel)
private theorem p43957799 : Nat.Prime 43957799 :=
  certified_prime (a:=7) (f:=[(2, 1), (21978899, 1)]) (.cons p2 (.cons p21978899 .nil)) (by decide +kernel)
private theorem p3252877127 : Nat.Prime 3252877127 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (43957799, 1)]) (.cons p2 (.cons p37 (.cons p43957799 .nil))) (by decide +kernel)
private theorem p27143 : Nat.Prime 27143 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (331, 1)]) (.cons p2 (.cons p41 (.cons p331 .nil))) (by decide +kernel)
private theorem p54287 : Nat.Prime 54287 :=
  certified_prime (a:=5) (f:=[(2, 1), (27143, 1)]) (.cons p2 (.cons p27143 .nil)) (by decide +kernel)
private theorem p23234837 : Nat.Prime 23234837 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (54287, 1)]) (.cons p2 (.cons p107 (.cons p54287 .nil))) (by decide +kernel)
private theorem p3252877181 : Nat.Prime 3252877181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23234837, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23234837 .nil)))) (by decide +kernel)
private theorem row14257 : Covered 14257 14258 :=
  one (certified_pair (j:=14257) (d:=27) p3252877127 p3252877181 (by decide +kernel))
private theorem p28513 : Nat.Prime 28513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3253333301 : Nat.Prime 3253333301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (163, 1), (28513, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p163 (.cons p28513 .nil))))) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p7165933 : Nat.Prime 7165933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (79, 1), (7559, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p7559 .nil)))) (by decide +kernel)
private theorem p3253333583 : Nat.Prime 3253333583 :=
  certified_prime (a:=5) (f:=[(2, 1), (227, 1), (7165933, 1)]) (.cons p2 (.cons p227 (.cons p7165933 .nil))) (by decide +kernel)
private theorem row14258 : Covered 14258 14259 :=
  one (certified_pair (j:=14258) (d:=141) p3253333301 p3253333583 (by decide +kernel))
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p161783 : Nat.Prime 161783 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (3517, 1)]) (.cons p2 (.cons p23 (.cons p3517 .nil))) (by decide +kernel)
private theorem p323567 : Nat.Prime 323567 :=
  certified_prime (a:=5) (f:=[(2, 1), (161783, 1)]) (.cons p2 (.cons p161783 .nil)) (by decide +kernel)
private theorem p3253789753 : Nat.Prime 3253789753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (419, 1), (323567, 1)]) (.cons p2 (.cons p3 (.cons p419 (.cons p323567 .nil)))) (by decide +kernel)
private theorem p1408567 : Nat.Prime 1408567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (59, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p173 .nil))))) (by decide +kernel)
private theorem p3253789771 : Nat.Prime 3253789771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (1408567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p1408567 .nil)))))) (by decide +kernel)
private theorem row14259 : Covered 14259 14260 :=
  one (certified_pair (j:=14259) (d:=9) p3253789753 p3253789771 (by decide +kernel))
private theorem p1720003 : Nat.Prime 1720003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (439, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p653 .nil)))) (by decide +kernel)
private theorem p1627122839 : Nat.Prime 1627122839 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (43, 1), (1720003, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p1720003 .nil)))) (by decide +kernel)
private theorem p3254245679 : Nat.Prime 3254245679 :=
  certified_prime (a:=11) (f:=[(2, 1), (1627122839, 1)]) (.cons p2 (.cons p1627122839 .nil)) (by decide +kernel)
private theorem p1734673 : Nat.Prime 1734673 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (71, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p509 .nil)))) (by decide +kernel)
private theorem p3254246549 : Nat.Prime 3254246549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1), (1734673, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p1734673 .nil)))) (by decide +kernel)
private theorem row14260 : Covered 14260 14261 :=
  one (certified_pair (j:=14260) (d:=435) p3254245679 p3254246549 (by decide +kernel))
private theorem p7673 : Nat.Prime 7673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p813675613 : Nat.Prime 813675613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7673, 1), (8837, 1)]) (.cons p2 (.cons p3 (.cons p7673 (.cons p8837 .nil)))) (by decide +kernel)
private theorem p3254702453 : Nat.Prime 3254702453 :=
  certified_prime (a:=2) (f:=[(2, 2), (813675613, 1)]) (.cons p2 (.cons p813675613 .nil)) (by decide +kernel)
private theorem p98801 : Nat.Prime 98801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3254702543 : Nat.Prime 3254702543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (181, 1), (98801, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p181 (.cons p98801 .nil))))) (by decide +kernel)
private theorem row14261 : Covered 14261 14262 :=
  one (certified_pair (j:=14261) (d:=45) p3254702453 p3254702543 (by decide +kernel))
private theorem p8611531 : Nat.Prime 8611531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (151, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p1901 .nil))))) (by decide +kernel)
private theorem p3255158719 : Nat.Prime 3255158719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (8611531, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8611531 .nil)))) (by decide +kernel)
private theorem p2152883 : Nat.Prime 2152883 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (47, 1), (619, 1)]) (.cons p2 (.cons p37 (.cons p47 (.cons p619 .nil)))) (by decide +kernel)
private theorem p271263259 : Nat.Prime 271263259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2152883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2152883 .nil)))) (by decide +kernel)
private theorem p3255159109 : Nat.Prime 3255159109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (271263259, 1)]) (.cons p2 (.cons p3 (.cons p271263259 .nil))) (by decide +kernel)
private theorem row14262 : Covered 14262 14263 :=
  one (certified_pair (j:=14262) (d:=195) p3255158719 p3255159109 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p3255615227 : Nat.Prime 3255615227 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (31, 1), (43, 1), (2477, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p31 (.cons p43 (.cons p2477 .nil)))))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3255615497 : Nat.Prime 3255615497 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (37, 1), (41, 1), (2017, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p41 (.cons p2017 .nil)))))) (by decide +kernel)
private theorem row14263 : Covered 14263 14264 :=
  one (certified_pair (j:=14263) (d:=135) p3255615227 p3255615497 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p65121431 : Nat.Prime 65121431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (263, 1), (2251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p263 (.cons p2251 .nil))))) (by decide +kernel)
private theorem p3256071551 : Nat.Prime 3256071551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (65121431, 1)]) (.cons p2 (.cons p5 (.cons p65121431 .nil))) (by decide +kernel)
private theorem p814018033 : Nat.Prime 814018033 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (1129, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p1129 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p3256072133 : Nat.Prime 3256072133 :=
  certified_prime (a:=2) (f:=[(2, 2), (814018033, 1)]) (.cons p2 (.cons p814018033 .nil)) (by decide +kernel)
private theorem row14264 : Covered 14264 14265 :=
  one (certified_pair (j:=14264) (d:=291) p3256071551 p3256072133 (by decide +kernel))
private theorem p707633 : Nat.Prime 707633 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (941, 1)]) (.cons p2 (.cons p47 (.cons p941 .nil))) (by decide +kernel)
private theorem p3256527067 : Nat.Prime 3256527067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (707633, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p707633 .nil))))) (by decide +kernel)
private theorem p3256529641 : Nat.Prime 3256529641 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (67, 1), (4451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p67 (.cons p4451 .nil))))))) (by decide +kernel)
private theorem row14265 : Covered 14265 14266 :=
  one (certified_pair (j:=14265) (d:=1287) p3256527067 p3256529641 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p22063 : Nat.Prime 22063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p3677 .nil))) (by decide +kernel)
private theorem p3256984187 : Nat.Prime 3256984187 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (2381, 1), (22063, 1)]) (.cons p2 (.cons p31 (.cons p2381 (.cons p22063 .nil)))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p407123201 : Nat.Prime 407123201 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 2), (11, 1), (5783, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5783 .nil)))) (by decide +kernel)
private theorem p3256985609 : Nat.Prime 3256985609 :=
  certified_prime (a:=3) (f:=[(2, 3), (407123201, 1)]) (.cons p2 (.cons p407123201 .nil)) (by decide +kernel)
private theorem row14266 : Covered 14266 14267 :=
  one (certified_pair (j:=14266) (d:=711) p3256984187 p3256985609 (by decide +kernel))
private theorem p6192853 : Nat.Prime 6192853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (113, 1), (4567, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p4567 .nil)))) (by decide +kernel)
private theorem p3257440679 : Nat.Prime 3257440679 :=
  certified_prime (a:=11) (f:=[(2, 1), (263, 1), (6192853, 1)]) (.cons p2 (.cons p263 (.cons p6192853 .nil))) (by decide +kernel)
private theorem p816811 : Nat.Prime 816811 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1433 .nil))))) (by decide +kernel)
private theorem p3257442269 : Nat.Prime 3257442269 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1), (816811, 1)]) (.cons p2 (.cons p997 (.cons p816811 .nil))) (by decide +kernel)
private theorem row14267 : Covered 14267 14268 :=
  one (certified_pair (j:=14267) (d:=795) p3257440679 p3257442269 (by decide +kernel))
private theorem p41767919 : Nat.Prime 41767919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3001, 1), (6959, 1)]) (.cons p2 (.cons p3001 (.cons p6959 .nil))) (by decide +kernel)
private theorem p3257897683 : Nat.Prime 3257897683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (41767919, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41767919 .nil)))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3257898481 : Nat.Prime 3257898481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (23, 1), (113, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p113 (.cons p1741 .nil)))))) (by decide +kernel)
private theorem row14268 : Covered 14268 14269 :=
  one (certified_pair (j:=14268) (d:=399) p3257897683 p3257898481 (by decide +kernel))
private theorem p28547 : Nat.Prime 28547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2039, 1)]) (.cons p2 (.cons p7 (.cons p2039 .nil))) (by decide +kernel)
private theorem p3258354581 : Nat.Prime 3258354581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (439, 1), (28547, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p439 (.cons p28547 .nil))))) (by decide +kernel)
private theorem p468289 : Nat.Prime 468289 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 3), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p3258354863 : Nat.Prime 3258354863 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (71, 1), (468289, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p468289 .nil)))) (by decide +kernel)
private theorem row14269 : Covered 14269 14270 :=
  one (certified_pair (j:=14269) (d:=141) p3258354581 p3258354863 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p50957 : Nat.Prime 50957 :=
  certified_prime (a:=2) (f:=[(2, 2), (12739, 1)]) (.cons p2 (.cons p12739 .nil)) (by decide +kernel)
private theorem p407657 : Nat.Prime 407657 :=
  certified_prime (a:=3) (f:=[(2, 3), (50957, 1)]) (.cons p2 (.cons p50957 .nil)) (by decide +kernel)
private theorem p3258810059 : Nat.Prime 3258810059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (571, 1), (407657, 1)]) (.cons p2 (.cons p7 (.cons p571 (.cons p407657 .nil)))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p464483 : Nat.Prime 464483 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (3271, 1)]) (.cons p2 (.cons p71 (.cons p3271 .nil))) (by decide +kernel)
private theorem p3258812729 : Nat.Prime 3258812729 :=
  certified_prime (a:=3) (f:=[(2, 3), (877, 1), (464483, 1)]) (.cons p2 (.cons p877 (.cons p464483 .nil))) (by decide +kernel)
private theorem row14270 : Covered 14270 14271 :=
  one (certified_pair (j:=14270) (d:=1335) p3258810059 p3258812729 (by decide +kernel))
private theorem p38800799 : Nat.Prime 38800799 :=
  certified_prime (a:=7) (f:=[(2, 1), (1871, 1), (10369, 1)]) (.cons p2 (.cons p1871 (.cons p10369 .nil))) (by decide +kernel)
private theorem p77601599 : Nat.Prime 77601599 :=
  certified_prime (a:=11) (f:=[(2, 1), (38800799, 1)]) (.cons p2 (.cons p38800799 .nil)) (by decide +kernel)
private theorem p3259267159 : Nat.Prime 3259267159 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (77601599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p77601599 .nil)))) (by decide +kernel)
private theorem p1775201 : Nat.Prime 1775201 :=
  certified_prime (a:=11) (f:=[(2, 5), (5, 2), (7, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p317 .nil)))) (by decide +kernel)
private theorem p3259269037 : Nat.Prime 3259269037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (17, 1), (1775201, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1775201 .nil)))) (by decide +kernel)
private theorem row14271 : Covered 14271 14272 :=
  one (certified_pair (j:=14271) (d:=939) p3259267159 p3259269037 (by decide +kernel))
private theorem p116418727 : Nat.Prime 116418727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (197, 1), (32831, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p32831 .nil)))) (by decide +kernel)
private theorem p3259724357 : Nat.Prime 3259724357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (116418727, 1)]) (.cons p2 (.cons p7 (.cons p116418727 .nil))) (by decide +kernel)
private theorem p902971 : Nat.Prime 902971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (79, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p127 .nil))))) (by decide +kernel)
private theorem p3259725311 : Nat.Prime 3259725311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 2), (902971, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p902971 .nil)))) (by decide +kernel)
private theorem row14272 : Covered 14272 14273 :=
  one (certified_pair (j:=14272) (d:=477) p3259724357 p3259725311 (by decide +kernel))
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1630090433 : Nat.Prime 1630090433 :=
  certified_prime (a:=3) (f:=[(2, 6), (97, 2), (2707, 1)]) (.cons p2 (.cons p97 (.cons p2707 .nil))) (by decide +kernel)
private theorem p3260180867 : Nat.Prime 3260180867 :=
  certified_prime (a:=2) (f:=[(2, 1), (1630090433, 1)]) (.cons p2 (.cons p1630090433 .nil)) (by decide +kernel)
private theorem p3260182337 : Nat.Prime 3260182337 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 2), (73, 1), (1933, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p1933 .nil)))) (by decide +kernel)
private theorem row14273 : Covered 14273 14274 :=
  one (certified_pair (j:=14273) (d:=735) p3260180867 p3260182337 (by decide +kernel))
private theorem p73309 : Nat.Prime 73309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p149 .nil)))) (by decide +kernel)
private theorem p3260637703 : Nat.Prime 3260637703 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (7, 1), (353, 1), (73309, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 (.cons p73309 .nil))))) (by decide +kernel)
private theorem p3260639101 : Nat.Prime 3260639101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (17, 1), (47, 1), (61, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 (.cons p61 (.cons p223 .nil))))))) (by decide +kernel)
private theorem row14274 : Covered 14274 14275 :=
  one (certified_pair (j:=14274) (d:=699) p3260637703 p3260639101 (by decide +kernel))
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p81527371 : Nat.Prime 81527371 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (263, 1), (10333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 (.cons p10333 .nil))))) (by decide +kernel)
private theorem p3261094841 : Nat.Prime 3261094841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (81527371, 1)]) (.cons p2 (.cons p5 (.cons p81527371 .nil))) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p16487 : Nat.Prime 16487 :=
  certified_prime (a:=5) (f:=[(2, 1), (8243, 1)]) (.cons p2 (.cons p8243 .nil)) (by decide +kernel)
private theorem p98899 : Nat.Prime 98899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p311 .nil)))) (by decide +kernel)
private theorem p3261095627 : Nat.Prime 3261095627 :=
  certified_prime (a:=2) (f:=[(2, 1), (16487, 1), (98899, 1)]) (.cons p2 (.cons p16487 (.cons p98899 .nil))) (by decide +kernel)
private theorem row14275 : Covered 14275 14276 :=
  one (certified_pair (j:=14275) (d:=393) p3261094841 p3261095627 (by decide +kernel))
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p1630775771 : Nat.Prime 1630775771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (31, 1), (131, 1), (3089, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p131 (.cons p3089 .nil)))))) (by decide +kernel)
private theorem p3261551543 : Nat.Prime 3261551543 :=
  certified_prime (a:=5) (f:=[(2, 1), (1630775771, 1)]) (.cons p2 (.cons p1630775771 .nil)) (by decide +kernel)
private theorem p11197 : Nat.Prime 11197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p3560647 : Nat.Prime 3560647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (11197, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p11197 .nil)))) (by decide +kernel)
private theorem p3261552653 : Nat.Prime 3261552653 :=
  certified_prime (a:=2) (f:=[(2, 2), (229, 1), (3560647, 1)]) (.cons p2 (.cons p229 (.cons p3560647 .nil))) (by decide +kernel)
private theorem row14276 : Covered 14276 14277 :=
  one (certified_pair (j:=14276) (d:=555) p3261551543 p3261552653 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p13940207 : Nat.Prime 13940207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 4), (2903, 1)]) (.cons p2 (.cons p7 (.cons p2903 .nil))) (by decide +kernel)
private theorem p3262008439 : Nat.Prime 3262008439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (13940207, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p13940207 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p3262009549 : Nat.Prime 3262009549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (3539, 1), (10973, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3539 (.cons p10973 .nil))))) (by decide +kernel)
private theorem row14277 : Covered 14277 14278 :=
  one (certified_pair (j:=14277) (d:=555) p3262008439 p3262009549 (by decide +kernel))
private theorem p3398401 : Nat.Prime 3398401 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 2), (5, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p326246497 : Nat.Prime 326246497 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (3398401, 1)]) (.cons p2 (.cons p3 (.cons p3398401 .nil))) (by decide +kernel)
private theorem p3262464971 : Nat.Prime 3262464971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (326246497, 1)]) (.cons p2 (.cons p5 (.cons p326246497 .nil))) (by decide +kernel)
private theorem p3262466873 : Nat.Prime 3262466873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (631, 1), (5431, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p631 (.cons p5431 .nil))))) (by decide +kernel)
private theorem row14278 : Covered 14278 14279 :=
  one (certified_pair (j:=14278) (d:=951) p3262464971 p3262466873 (by decide +kernel))
private theorem p1262741 : Nat.Prime 1262741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (3323, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3323 .nil)))) (by decide +kernel)
private theorem p47984159 : Nat.Prime 47984159 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (1262741, 1)]) (.cons p2 (.cons p19 (.cons p1262741 .nil))) (by decide +kernel)
private theorem p3262922813 : Nat.Prime 3262922813 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (47984159, 1)]) (.cons p2 (.cons p17 (.cons p47984159 .nil))) (by decide +kernel)
private theorem p101333 : Nat.Prime 101333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p9322637 : Nat.Prime 9322637 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (101333, 1)]) (.cons p2 (.cons p23 (.cons p101333 .nil))) (by decide +kernel)
private theorem p3262922951 : Nat.Prime 3262922951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (9322637, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9322637 .nil)))) (by decide +kernel)
private theorem row14279 : Covered 14279 14280 :=
  one (certified_pair (j:=14279) (d:=69) p3262922813 p3262922951 (by decide +kernel))
private theorem p126517 : Nat.Prime 126517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p811 .nil)))) (by decide +kernel)
private theorem p3263379499 : Nat.Prime 3263379499 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 2), (1433, 1), (126517, 1)]) (.cons p2 (.cons p3 (.cons p1433 (.cons p126517 .nil)))) (by decide +kernel)
private theorem p7998481 : Nat.Prime 7998481 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 3), (5, 1), (7, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p3263380249 : Nat.Prime 3263380249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (7998481, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7998481 .nil)))) (by decide +kernel)
private theorem row14280 : Covered 14280 14281 :=
  one (certified_pair (j:=14280) (d:=375) p3263379499 p3263380249 (by decide +kernel))
private theorem p78157 : Nat.Prime 78157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p14068261 : Nat.Prime 14068261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (78157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p78157 .nil)))) (by decide +kernel)
private theorem p3263836553 : Nat.Prime 3263836553 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (14068261, 1)]) (.cons p2 (.cons p29 (.cons p14068261 .nil))) (by decide +kernel)
private theorem p95995213 : Nat.Prime 95995213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (199, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p199 (.cons p659 .nil))))) (by decide +kernel)
private theorem p3263837243 : Nat.Prime 3263837243 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (95995213, 1)]) (.cons p2 (.cons p17 (.cons p95995213 .nil))) (by decide +kernel)
private theorem row14281 : Covered 14281 14282 :=
  one (certified_pair (j:=14281) (d:=345) p3263836553 p3263837243 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p782429 : Nat.Prime 782429 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (4549, 1)]) (.cons p2 (.cons p43 (.cons p4549 .nil))) (by decide +kernel)
private theorem p3264293789 : Nat.Prime 3264293789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (149, 1), (782429, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p782429 .nil)))) (by decide +kernel)
private theorem p78707 : Nat.Prime 78707 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3264294119 : Nat.Prime 3264294119 :=
  certified_prime (a:=7) (f:=[(2, 1), (89, 1), (233, 1), (78707, 1)]) (.cons p2 (.cons p89 (.cons p233 (.cons p78707 .nil)))) (by decide +kernel)
private theorem row14282 : Covered 14282 14283 :=
  one (certified_pair (j:=14282) (d:=165) p3264293789 p3264294119 (by decide +kernel))
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p36275011 : Nat.Prime 36275011 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (9521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p9521 .nil))))) (by decide +kernel)
private theorem p3264750991 : Nat.Prime 3264750991 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (36275011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36275011 .nil)))) (by decide +kernel)
private theorem p3264751093 : Nat.Prime 3264751093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (43, 1), (271, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p271 (.cons p631 .nil)))))) (by decide +kernel)
private theorem row14283 : Covered 14283 14284 :=
  one (certified_pair (j:=14283) (d:=51) p3264750991 p3264751093 (by decide +kernel))
private theorem p532313 : Nat.Prime 532313 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p263 .nil)))) (by decide +kernel)
private theorem p3265207943 : Nat.Prime 3265207943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3067, 1), (532313, 1)]) (.cons p2 (.cons p3067 (.cons p532313 .nil))) (by decide +kernel)
private theorem p3265208381 : Nat.Prime 3265208381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (83, 1), (487, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p487 (.cons p577 .nil)))))) (by decide +kernel)
private theorem row14284 : Covered 14284 14285 :=
  one (certified_pair (j:=14284) (d:=219) p3265207943 p3265208381 (by decide +kernel))
private theorem p77239 : Nat.Prime 77239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613 .nil)))) (by decide +kernel)
private theorem p3265664921 : Nat.Prime 3265664921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (151, 1), (77239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 (.cons p77239 .nil))))) (by decide +kernel)
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p33317 : Nat.Prime 33317 :=
  certified_prime (a:=2) (f:=[(2, 2), (8329, 1)]) (.cons p2 (.cons p8329 .nil)) (by decide +kernel)
private theorem p49009 : Nat.Prime 49009 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p3265665707 : Nat.Prime 3265665707 :=
  certified_prime (a:=2) (f:=[(2, 1), (33317, 1), (49009, 1)]) (.cons p2 (.cons p33317 (.cons p49009 .nil))) (by decide +kernel)
private theorem row14285 : Covered 14285 14286 :=
  one (certified_pair (j:=14285) (d:=393) p3265664921 p3265665707 (by decide +kernel))
private theorem p169159 : Nat.Prime 169159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 .nil)))) (by decide +kernel)
private theorem p3266121973 : Nat.Prime 3266121973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1609, 1), (169159, 1)]) (.cons p2 (.cons p3 (.cons p1609 (.cons p169159 .nil)))) (by decide +kernel)
private theorem p3944593 : Nat.Prime 3944593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (23, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p397 .nil)))) (by decide +kernel)
private theorem p181451279 : Nat.Prime 181451279 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (3944593, 1)]) (.cons p2 (.cons p23 (.cons p3944593 .nil))) (by decide +kernel)
private theorem p3266123023 : Nat.Prime 3266123023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181451279, 1)]) (.cons p2 (.cons p3 (.cons p181451279 .nil))) (by decide +kernel)
private theorem row14286 : Covered 14286 14287 :=
  one (certified_pair (j:=14286) (d:=525) p3266121973 p3266123023 (by decide +kernel))
private theorem p355063 : Nat.Prime 355063 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (17, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p408322451 : Nat.Prime 408322451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (23, 1), (355063, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p355063 .nil)))) (by decide +kernel)
private theorem p3266579609 : Nat.Prime 3266579609 :=
  certified_prime (a:=3) (f:=[(2, 3), (408322451, 1)]) (.cons p2 (.cons p408322451 .nil)) (by decide +kernel)
private theorem p17713 : Nat.Prime 17713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p212557 : Nat.Prime 212557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17713, 1)]) (.cons p2 (.cons p3 (.cons p17713 .nil))) (by decide +kernel)
private theorem p850229 : Nat.Prime 850229 :=
  certified_prime (a:=2) (f:=[(2, 2), (212557, 1)]) (.cons p2 (.cons p212557 .nil)) (by decide +kernel)
private theorem p3266579819 : Nat.Prime 3266579819 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (113, 1), (850229, 1)]) (.cons p2 (.cons p17 (.cons p113 (.cons p850229 .nil)))) (by decide +kernel)
private theorem row14287 : Covered 14287 14288 :=
  one (certified_pair (j:=14287) (d:=105) p3266579609 p3266579819 (by decide +kernel))
private theorem p16363 : Nat.Prime 16363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3267036581 : Nat.Prime 3267036581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (149, 1), (16363, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p149 (.cons p16363 .nil))))) (by decide +kernel)
private theorem p30821107 : Nat.Prime 30821107 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2089, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p2089 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p3267037343 : Nat.Prime 3267037343 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (30821107, 1)]) (.cons p2 (.cons p53 (.cons p30821107 .nil))) (by decide +kernel)
private theorem row14288 : Covered 14288 14289 :=
  one (certified_pair (j:=14288) (d:=381) p3267036581 p3267037343 (by decide +kernel))
private theorem p9230209 : Nat.Prime 9230209 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (13, 1), (43, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3267493987 : Nat.Prime 3267493987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (9230209, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p9230209 .nil)))) (by decide +kernel)
private theorem p55889 : Nat.Prime 55889 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (499, 1)]) (.cons p2 (.cons p7 (.cons p499 .nil))) (by decide +kernel)
private theorem p3267494497 : Nat.Prime 3267494497 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (29, 1), (55889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p55889 .nil))))) (by decide +kernel)
private theorem row14289 : Covered 14289 14290 :=
  one (certified_pair (j:=14289) (d:=255) p3267493987 p3267494497 (by decide +kernel))
private theorem p233759 : Nat.Prime 233759 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (59, 1), (283, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p283 .nil)))) (by decide +kernel)
private theorem p7012771 : Nat.Prime 7012771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (233759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233759 .nil)))) (by decide +kernel)
private theorem p3267951287 : Nat.Prime 3267951287 :=
  certified_prime (a:=5) (f:=[(2, 1), (233, 1), (7012771, 1)]) (.cons p2 (.cons p233 (.cons p7012771 .nil))) (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3267951821 : Nat.Prime 3267951821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (277, 1), (4957, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p277 (.cons p4957 .nil)))))) (by decide +kernel)
private theorem row14290 : Covered 14290 14291 :=
  one (certified_pair (j:=14290) (d:=267) p3267951287 p3267951821 (by decide +kernel))
private theorem p13627 : Nat.Prime 13627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p3268408697 : Nat.Prime 3268408697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (4283, 1), (13627, 1)]) (.cons p2 (.cons p7 (.cons p4283 (.cons p13627 .nil)))) (by decide +kernel)
private theorem p108161 : Nat.Prime 108161 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3268409099 : Nat.Prime 3268409099 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (521, 1), (108161, 1)]) (.cons p2 (.cons p29 (.cons p521 (.cons p108161 .nil)))) (by decide +kernel)
private theorem row14291 : Covered 14291 14292 :=
  one (certified_pair (j:=14291) (d:=201) p3268408697 p3268409099 (by decide +kernel))
private theorem p3268866049 : Nat.Prime 3268866049 :=
  certified_prime (a:=13) (f:=[(2, 12), (3, 1), (7, 2), (61, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p89 .nil))))) (by decide +kernel)
private theorem p2010373 : Nat.Prime 2010373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p263 .nil))))) (by decide +kernel)
private theorem p3268866499 : Nat.Prime 3268866499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (271, 1), (2010373, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p2010373 .nil)))) (by decide +kernel)
private theorem row14292 : Covered 14292 14293 :=
  one (certified_pair (j:=14292) (d:=225) p3268866049 p3268866499 (by decide +kernel))
private theorem p39607 : Nat.Prime 39607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1108997 : Nat.Prime 1108997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (39607, 1)]) (.cons p2 (.cons p7 (.cons p39607 .nil))) (by decide +kernel)
private theorem p3269323157 : Nat.Prime 3269323157 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (67, 1), (1108997, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p1108997 .nil)))) (by decide +kernel)
private theorem p26293 : Nat.Prime 26293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p62171 : Nat.Prime 62171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6217, 1)]) (.cons p2 (.cons p5 (.cons p6217 .nil))) (by decide +kernel)
private theorem p3269324207 : Nat.Prime 3269324207 :=
  certified_prime (a:=5) (f:=[(2, 1), (26293, 1), (62171, 1)]) (.cons p2 (.cons p26293 (.cons p62171 .nil))) (by decide +kernel)
private theorem row14293 : Covered 14293 14294 :=
  one (certified_pair (j:=14293) (d:=525) p3269323157 p3269324207 (by decide +kernel))
private theorem p13855001 : Nat.Prime 13855001 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 4), (17, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p163 .nil)))) (by decide +kernel)
private theorem p3269780237 : Nat.Prime 3269780237 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (13855001, 1)]) (.cons p2 (.cons p59 (.cons p13855001 .nil))) (by decide +kernel)
private theorem p37907 : Nat.Prime 37907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1723, 1)]) (.cons p2 (.cons p11 (.cons p1723 .nil))) (by decide +kernel)
private theorem p3269782007 : Nat.Prime 3269782007 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (43, 1), (59, 1), (37907, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p59 (.cons p37907 .nil))))) (by decide +kernel)
private theorem row14294 : Covered 14294 14295 :=
  one (certified_pair (j:=14294) (d:=885) p3269780237 p3269782007 (by decide +kernel))
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p71387 : Nat.Prime 71387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5099, 1)]) (.cons p2 (.cons p7 (.cons p5099 .nil))) (by decide +kernel)
private theorem p3270238471 : Nat.Prime 3270238471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (509, 1), (71387, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 (.cons p71387 .nil))))) (by decide +kernel)
private theorem p11848691 : Nat.Prime 11848691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (24181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p24181 .nil)))) (by decide +kernel)
private theorem p3270238717 : Nat.Prime 3270238717 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (23, 1), (11848691, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p11848691 .nil)))) (by decide +kernel)
private theorem row14295 : Covered 14295 14296 :=
  one (certified_pair (j:=14295) (d:=123) p3270238471 p3270238717 (by decide +kernel))
private theorem p209983 : Nat.Prime 209983 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (79, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p443 .nil)))) (by decide +kernel)
private theorem p13858879 : Nat.Prime 13858879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (209983, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p209983 .nil)))) (by decide +kernel)
private theorem p1635347723 : Nat.Prime 1635347723 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (13858879, 1)]) (.cons p2 (.cons p59 (.cons p13858879 .nil))) (by decide +kernel)
private theorem p3270695447 : Nat.Prime 3270695447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1635347723, 1)]) (.cons p2 (.cons p1635347723 .nil)) (by decide +kernel)
private theorem p74334017 : Nat.Prime 74334017 :=
  certified_prime (a:=3) (f:=[(2, 6), (563, 1), (2063, 1)]) (.cons p2 (.cons p563 (.cons p2063 .nil))) (by decide +kernel)
private theorem p3270696749 : Nat.Prime 3270696749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (74334017, 1)]) (.cons p2 (.cons p11 (.cons p74334017 .nil))) (by decide +kernel)
private theorem row14296 : Covered 14296 14297 :=
  one (certified_pair (j:=14296) (d:=651) p3270695447 p3270696749 (by decide +kernel))
private theorem p3271153271 : Nat.Prime 3271153271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 3), (11, 1), (181, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p181 (.cons p479 .nil)))))) (by decide +kernel)
private theorem p333383 : Nat.Prime 333383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23813, 1)]) (.cons p2 (.cons p7 (.cons p23813 .nil))) (by decide +kernel)
private theorem p3271153997 : Nat.Prime 3271153997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (223, 1), (333383, 1)]) (.cons p2 (.cons p11 (.cons p223 (.cons p333383 .nil)))) (by decide +kernel)
private theorem row14297 : Covered 14297 14298 :=
  one (certified_pair (j:=14297) (d:=363) p3271153271 p3271153997 (by decide +kernel))
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p3271611073 : Nat.Prime 3271611073 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1), (67, 1), (6203, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p67 (.cons p6203 .nil))))) (by decide +kernel)
private theorem p49057 : Nat.Prime 49057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3271611331 : Nat.Prime 3271611331 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1), (19, 1), (49057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p49057 .nil)))))) (by decide +kernel)
private theorem row14298 : Covered 14298 14299 :=
  one (certified_pair (j:=14298) (d:=129) p3271611073 p3271611331 (by decide +kernel))
private theorem p97441 : Nat.Prime 97441 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p3272068781 : Nat.Prime 3272068781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (73, 1), (97441, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p73 (.cons p97441 .nil))))) (by decide +kernel)
private theorem p3272068823 : Nat.Prime 3272068823 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (313, 1), (643, 1), (739, 1)]) (.cons p2 (.cons p11 (.cons p313 (.cons p643 (.cons p739 .nil))))) (by decide +kernel)
private theorem row14299 : Covered 14299 14300 :=
  one (certified_pair (j:=14299) (d:=21) p3272068781 p3272068823 (by decide +kernel))
private theorem p39373 : Nat.Prime 39373 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p193 .nil)))) (by decide +kernel)
private theorem p3272526269 : Nat.Prime 3272526269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1889, 1), (39373, 1)]) (.cons p2 (.cons p11 (.cons p1889 (.cons p39373 .nil)))) (by decide +kernel)
private theorem p7829011 : Nat.Prime 7829011 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p3272526599 : Nat.Prime 3272526599 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (7829011, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p7829011 .nil)))) (by decide +kernel)
private theorem row14300 : Covered 14300 14301 :=
  one (certified_pair (j:=14300) (d:=165) p3272526269 p3272526599 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p3272983963 : Nat.Prime 3272983963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (3023, 1), (4877, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3023 (.cons p4877 .nil))))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p3272984233 : Nat.Prime 3272984233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (173, 1), (5927, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p173 (.cons p5927 .nil)))))) (by decide +kernel)
private theorem row14301 : Covered 14301 14302 :=
  one (certified_pair (j:=14301) (d:=135) p3272983963 p3272984233 (by decide +kernel))
private theorem p15131 : Nat.Prime 15131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4387991 : Nat.Prime 4387991 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (29, 1), (15131, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p15131 .nil)))) (by decide +kernel)
private theorem p3273441287 : Nat.Prime 3273441287 :=
  certified_prime (a:=5) (f:=[(2, 1), (373, 1), (4387991, 1)]) (.cons p2 (.cons p373 (.cons p4387991 .nil))) (by decide +kernel)
private theorem p86599 : Nat.Prime 86599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p283 .nil)))) (by decide +kernel)
private theorem p32734423 : Nat.Prime 32734423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (86599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p86599 .nil)))) (by decide +kernel)
private theorem p3273442301 : Nat.Prime 3273442301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (32734423, 1)]) (.cons p2 (.cons p5 (.cons p32734423 .nil))) (by decide +kernel)
private theorem row14302 : Covered 14302 14303 :=
  one (certified_pair (j:=14302) (d:=507) p3273441287 p3273442301 (by decide +kernel))
private theorem p3273899357 : Nat.Prime 3273899357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (79, 1), (257, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p79 (.cons p257 (.cons p443 .nil)))))) (by decide +kernel)
private theorem p3273899687 : Nat.Prime 3273899687 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1), (241, 1), (1153, 1)]) (.cons p2 (.cons p43 (.cons p137 (.cons p241 (.cons p1153 .nil))))) (by decide +kernel)
private theorem row14303 : Covered 14303 14304 :=
  one (certified_pair (j:=14303) (d:=165) p3273899357 p3273899687 (by decide +kernel))
private theorem p3274357171 : Nat.Prime 3274357171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (41, 1), (89, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p89 (.cons p4273 .nil))))))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p3274357393 : Nat.Prime 3274357393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (31, 1), (139, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p139 (.cons p1759 .nil))))) (by decide +kernel)
private theorem row14304 : Covered 14304 14305 :=
  one (certified_pair (j:=14304) (d:=111) p3274357171 p3274357393 (by decide +kernel))
private theorem p395891 : Nat.Prime 395891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 (.cons p61 .nil))))) (by decide +kernel)
private theorem p791783 : Nat.Prime 791783 :=
  certified_prime (a:=5) (f:=[(2, 1), (395891, 1)]) (.cons p2 (.cons p395891 .nil)) (by decide +kernel)
private theorem p3274814489 : Nat.Prime 3274814489 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (47, 1), (791783, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p791783 .nil)))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p720373 : Nat.Prime 720373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (173, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p347 .nil)))) (by decide +kernel)
private theorem p3274815659 : Nat.Prime 3274815659 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1), (720373, 1)]) (.cons p2 (.cons p2273 (.cons p720373 .nil))) (by decide +kernel)
private theorem row14305 : Covered 14305 14306 :=
  one (certified_pair (j:=14305) (d:=585) p3274814489 p3274815659 (by decide +kernel))
private theorem p3275271749 : Nat.Prime 3275271749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (71, 1), (199, 1), (487, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 (.cons p199 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p193597 : Nat.Prime 193597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p73 .nil))))) (by decide +kernel)
private theorem p3275274047 : Nat.Prime 3275274047 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (769, 1), (193597, 1)]) (.cons p2 (.cons p11 (.cons p769 (.cons p193597 .nil)))) (by decide +kernel)
private theorem row14306 : Covered 14306 14307 :=
  one (certified_pair (j:=14306) (d:=1149) p3275271749 p3275274047 (by decide +kernel))
private theorem p10705001 : Nat.Prime 10705001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 4), (2141, 1)]) (.cons p2 (.cons p5 (.cons p2141 .nil))) (by decide +kernel)
private theorem p3275730307 : Nat.Prime 3275730307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (10705001, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p10705001 .nil)))) (by decide +kernel)
private theorem p24373 : Nat.Prime 24373 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p3275731201 : Nat.Prime 3275731201 :=
  certified_prime (a:=17) (f:=[(2, 8), (3, 1), (5, 2), (7, 1), (24373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p24373 .nil))))) (by decide +kernel)
private theorem row14307 : Covered 14307 14308 :=
  one (certified_pair (j:=14307) (d:=447) p3275730307 p3275731201 (by decide +kernel))
private theorem p819047113 : Nat.Prime 819047113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (23, 1), (311, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p311 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p3276188453 : Nat.Prime 3276188453 :=
  certified_prime (a:=2) (f:=[(2, 2), (819047113, 1)]) (.cons p2 (.cons p819047113 .nil)) (by decide +kernel)
private theorem p19271699 : Nat.Prime 19271699 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (269, 1), (317, 1)]) (.cons p2 (.cons p113 (.cons p269 (.cons p317 .nil)))) (by decide +kernel)
private theorem p3276188831 : Nat.Prime 3276188831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (19271699, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19271699 .nil)))) (by decide +kernel)
private theorem row14308 : Covered 14308 14309 :=
  one (certified_pair (j:=14308) (d:=189) p3276188453 p3276188831 (by decide +kernel))
private theorem p123377 : Nat.Prime 123377 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (701, 1)]) (.cons p2 (.cons p11 (.cons p701 .nil))) (by decide +kernel)
private theorem p3276646367 : Nat.Prime 3276646367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (271, 1), (123377, 1)]) (.cons p2 (.cons p7 (.cons p271 (.cons p123377 .nil)))) (by decide +kernel)
private theorem p11221393 : Nat.Prime 11221393 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (13, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p367 .nil))))) (by decide +kernel)
private theorem p3276646757 : Nat.Prime 3276646757 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (11221393, 1)]) (.cons p2 (.cons p73 (.cons p11221393 .nil))) (by decide +kernel)
private theorem row14309 : Covered 14309 14310 :=
  one (certified_pair (j:=14309) (d:=195) p3276646367 p3276646757 (by decide +kernel))
private theorem p425377 : Nat.Prime 425377 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p3277104409 : Nat.Prime 3277104409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (107, 1), (425377, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p425377 .nil)))) (by decide +kernel)
private theorem p70621 : Nat.Prime 70621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 .nil))))) (by decide +kernel)
private theorem p423727 : Nat.Prime 423727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (70621, 1)]) (.cons p2 (.cons p3 (.cons p70621 .nil))) (by decide +kernel)
private theorem p3277104619 : Nat.Prime 3277104619 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (1289, 1), (423727, 1)]) (.cons p2 (.cons p3 (.cons p1289 (.cons p423727 .nil)))) (by decide +kernel)
private theorem row14310 : Covered 14310 14311 :=
  one (certified_pair (j:=14310) (d:=105) p3277104409 p3277104619 (by decide +kernel))
private theorem p3277562177 : Nat.Prime 3277562177 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 2), (73, 1), (103, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p103 (.cons p139 .nil))))) (by decide +kernel)
private theorem p26865269 : Nat.Prime 26865269 :=
  certified_prime (a:=2) (f:=[(2, 2), (2141, 1), (3137, 1)]) (.cons p2 (.cons p2141 (.cons p3137 .nil))) (by decide +kernel)
private theorem p3277562819 : Nat.Prime 3277562819 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (26865269, 1)]) (.cons p2 (.cons p61 (.cons p26865269 .nil))) (by decide +kernel)
private theorem row14311 : Covered 14311 14312 :=
  one (certified_pair (j:=14311) (d:=321) p3277562177 p3277562819 (by decide +kernel))
private theorem p5593891 : Nat.Prime 5593891 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (199, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 (.cons p937 .nil))))) (by decide +kernel)
private theorem p3278020127 : Nat.Prime 3278020127 :=
  certified_prime (a:=5) (f:=[(2, 1), (293, 1), (5593891, 1)]) (.cons p2 (.cons p293 (.cons p5593891 .nil))) (by decide +kernel)
private theorem p3278020901 : Nat.Prime 3278020901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (197, 1), (2161, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p197 (.cons p2161 .nil)))))) (by decide +kernel)
private theorem row14312 : Covered 14312 14313 :=
  one (certified_pair (j:=14312) (d:=387) p3278020127 p3278020901 (by decide +kernel))
private theorem p152459 : Nat.Prime 152459 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (2459, 1)]) (.cons p2 (.cons p31 (.cons p2459 .nil))) (by decide +kernel)
private theorem p19514753 : Nat.Prime 19514753 :=
  certified_prime (a:=3) (f:=[(2, 7), (152459, 1)]) (.cons p2 (.cons p152459 .nil)) (by decide +kernel)
private theorem p273206543 : Nat.Prime 273206543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19514753, 1)]) (.cons p2 (.cons p7 (.cons p19514753 .nil))) (by decide +kernel)
private theorem p3278478517 : Nat.Prime 3278478517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (273206543, 1)]) (.cons p2 (.cons p3 (.cons p273206543 .nil))) (by decide +kernel)
private theorem p3278478607 : Nat.Prime 3278478607 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (557, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p557 (.cons p1279 .nil)))))) (by decide +kernel)
private theorem row14313 : Covered 14313 14314 :=
  one (certified_pair (j:=14313) (d:=45) p3278478517 p3278478607 (by decide +kernel))
private theorem p243787 : Nat.Prime 243787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p991 .nil)))) (by decide +kernel)
private theorem p3278935151 : Nat.Prime 3278935151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (269, 1), (243787, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p243787 .nil)))) (by decide +kernel)
private theorem p9931 : Nat.Prime 9931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p3278938133 : Nat.Prime 3278938133 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (419, 1), (9931, 1)]) (.cons p2 (.cons p197 (.cons p419 (.cons p9931 .nil)))) (by decide +kernel)
private theorem row14314 : Covered 14314 14315 :=
  one (certified_pair (j:=14314) (d:=1491) p3278935151 p3278938133 (by decide +kernel))
private theorem p590669 : Nat.Prime 590669 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (307, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p307 .nil)))) (by decide +kernel)
private theorem p3279394289 : Nat.Prime 3279394289 :=
  certified_prime (a:=3) (f:=[(2, 4), (347, 1), (590669, 1)]) (.cons p2 (.cons p347 (.cons p590669 .nil))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p149063419 : Nat.Prime 149063419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (607, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p607 (.cons p1949 .nil))))) (by decide +kernel)
private theorem p3279395219 : Nat.Prime 3279395219 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (149063419, 1)]) (.cons p2 (.cons p11 (.cons p149063419 .nil))) (by decide +kernel)
private theorem row14315 : Covered 14315 14316 :=
  one (certified_pair (j:=14315) (d:=465) p3279394289 p3279395219 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p113153 : Nat.Prime 113153 :=
  certified_prime (a:=3) (f:=[(2, 9), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p3279852859 : Nat.Prime 3279852859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4831, 1), (113153, 1)]) (.cons p2 (.cons p3 (.cons p4831 (.cons p113153 .nil)))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p45553513 : Nat.Prime 45553513 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (37, 1), (43, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p3279852937 : Nat.Prime 3279852937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (45553513, 1)]) (.cons p2 (.cons p3 (.cons p45553513 .nil))) (by decide +kernel)
private theorem row14316 : Covered 14316 14317 :=
  one (certified_pair (j:=14316) (d:=39) p3279852859 p3279852937 (by decide +kernel))
private theorem p59629 : Nat.Prime 59629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4969, 1)]) (.cons p2 (.cons p3 (.cons p4969 .nil))) (by decide +kernel)
private theorem p3280310549 : Nat.Prime 3280310549 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (809, 1), (59629, 1)]) (.cons p2 (.cons p17 (.cons p809 (.cons p59629 .nil)))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1640155799 : Nat.Prime 1640155799 :=
  certified_prime (a:=7) (f:=[(2, 1), (139, 1), (1583, 1), (3727, 1)]) (.cons p2 (.cons p139 (.cons p1583 (.cons p3727 .nil)))) (by decide +kernel)
private theorem p3280311599 : Nat.Prime 3280311599 :=
  certified_prime (a:=11) (f:=[(2, 1), (1640155799, 1)]) (.cons p2 (.cons p1640155799 .nil)) (by decide +kernel)
private theorem row14317 : Covered 14317 14318 :=
  one (certified_pair (j:=14317) (d:=525) p3280310549 p3280311599 (by decide +kernel))
private theorem p10792003 : Nat.Prime 10792003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (29, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p367 .nil))))) (by decide +kernel)
private theorem p3280768913 : Nat.Prime 3280768913 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (10792003, 1)]) (.cons p2 (.cons p19 (.cons p10792003 .nil))) (by decide +kernel)
private theorem p3280769651 : Nat.Prime 3280769651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (37, 1), (73, 1), (1429, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p73 (.cons p1429 .nil)))))) (by decide +kernel)
private theorem row14318 : Covered 14318 14319 :=
  one (certified_pair (j:=14318) (d:=369) p3280768913 p3280769651 (by decide +kernel))
private theorem p546871231 : Nat.Prime 546871231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (23, 1), (83, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p83 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem p3281227387 : Nat.Prime 3281227387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (546871231, 1)]) (.cons p2 (.cons p3 (.cons p546871231 .nil))) (by decide +kernel)
private theorem p849179 : Nat.Prime 849179 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 4), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p3281227657 : Nat.Prime 3281227657 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (849179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p849179 .nil))))) (by decide +kernel)
private theorem row14319 : Covered 14319 14320 :=
  one (certified_pair (j:=14319) (d:=135) p3281227387 p3281227657 (by decide +kernel))
private theorem p14449 : Nat.Prime 14449 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p16223 : Nat.Prime 16223 :=
  certified_prime (a:=5) (f:=[(2, 1), (8111, 1)]) (.cons p2 (.cons p8111 .nil)) (by decide +kernel)
private theorem p3281685779 : Nat.Prime 3281685779 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (14449, 1), (16223, 1)]) (.cons p2 (.cons p7 (.cons p14449 (.cons p16223 .nil)))) (by decide +kernel)
private theorem p186799 : Nat.Prime 186799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p191 .nil)))) (by decide +kernel)
private theorem p3362383 : Nat.Prime 3362383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (186799, 1)]) (.cons p2 (.cons p3 (.cons p186799 .nil))) (by decide +kernel)
private theorem p3281685809 : Nat.Prime 3281685809 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (3362383, 1)]) (.cons p2 (.cons p61 (.cons p3362383 .nil))) (by decide +kernel)
private theorem row14320 : Covered 14320 14321 :=
  one (certified_pair (j:=14320) (d:=15) p3281685779 p3281685809 (by decide +kernel))
private theorem p8629 : Nat.Prime 8629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p190181 : Nat.Prime 190181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p257 .nil)))) (by decide +kernel)
private theorem p3282143699 : Nat.Prime 3282143699 :=
  certified_prime (a:=2) (f:=[(2, 1), (8629, 1), (190181, 1)]) (.cons p2 (.cons p8629 (.cons p190181 .nil))) (by decide +kernel)
private theorem p5544163 : Nat.Prime 5544163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (19, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p29 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p3282144497 : Nat.Prime 3282144497 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (5544163, 1)]) (.cons p2 (.cons p37 (.cons p5544163 .nil))) (by decide +kernel)
private theorem row14321 : Covered 14321 14322 :=
  one (certified_pair (j:=14321) (d:=399) p3282143699 p3282144497 (by decide +kernel))
private theorem p65521 : Nat.Prime 65521 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3282602101 : Nat.Prime 3282602101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (167, 1), (65521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p65521 .nil))))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p3282602767 : Nat.Prime 3282602767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (1709, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p1709 (.cons p2833 .nil))))) (by decide +kernel)
private theorem row14322 : Covered 14322 14323 :=
  one (certified_pair (j:=14322) (d:=333) p3282602101 p3282602767 (by decide +kernel))
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p26669 : Nat.Prime 26669 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (113, 1)]) (.cons p2 (.cons p59 (.cons p113 .nil))) (by decide +kernel)
private theorem p3283060577 : Nat.Prime 3283060577 :=
  certified_prime (a:=3) (f:=[(2, 5), (3847, 1), (26669, 1)]) (.cons p2 (.cons p3847 (.cons p26669 .nil))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p1553009 : Nat.Prime 1553009 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (3347, 1)]) (.cons p2 (.cons p29 (.cons p3347 .nil))) (by decide +kernel)
private theorem p3283061027 : Nat.Prime 3283061027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (151, 1), (1553009, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p1553009 .nil)))) (by decide +kernel)
private theorem row14323 : Covered 14323 14324 :=
  one (certified_pair (j:=14323) (d:=225) p3283060577 p3283061027 (by decide +kernel))
private theorem p79481 : Nat.Prime 79481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (1987, 1)]) (.cons p2 (.cons p5 (.cons p1987 .nil))) (by decide +kernel)
private theorem p3283519073 : Nat.Prime 3283519073 :=
  certified_prime (a:=3) (f:=[(2, 5), (1291, 1), (79481, 1)]) (.cons p2 (.cons p1291 (.cons p79481 .nil))) (by decide +kernel)
private theorem p3283519331 : Nat.Prime 3283519331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (23, 1), (59, 1), (2659, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p59 (.cons p2659 .nil))))))) (by decide +kernel)
private theorem row14324 : Covered 14324 14325 :=
  one (certified_pair (j:=14324) (d:=129) p3283519073 p3283519331 (by decide +kernel))
private theorem p49559 : Nat.Prime 49559 :=
  certified_prime (a:=11) (f:=[(2, 1), (71, 1), (349, 1)]) (.cons p2 (.cons p71 (.cons p349 .nil))) (by decide +kernel)
private theorem p3283977577 : Nat.Prime 3283977577 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (11, 1), (251, 1), (49559, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 (.cons p49559 .nil))))) (by decide +kernel)
private theorem p3283977691 : Nat.Prime 3283977691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (29, 1), (173, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p173 (.cons p1039 .nil))))))) (by decide +kernel)
private theorem row14325 : Covered 14325 14326 :=
  one (certified_pair (j:=14325) (d:=57) p3283977577 p3283977691 (by decide +kernel))
private theorem p34940809 : Nat.Prime 34940809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (7, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7703 .nil)))) (by decide +kernel)
private theorem p3284436047 : Nat.Prime 3284436047 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (34940809, 1)]) (.cons p2 (.cons p47 (.cons p34940809 .nil))) (by decide +kernel)
private theorem p37369 : Nat.Prime 37369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p3284436149 : Nat.Prime 3284436149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (73, 1), (37369, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p73 (.cons p37369 .nil))))) (by decide +kernel)
private theorem row14326 : Covered 14326 14327 :=
  one (certified_pair (j:=14326) (d:=51) p3284436047 p3284436149 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p266891 : Nat.Prime 266891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (2053, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2053 .nil)))) (by decide +kernel)
private theorem p3284894429 : Nat.Prime 3284894429 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (181, 1), (266891, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p266891 .nil)))) (by decide +kernel)
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p3284894759 : Nat.Prime 3284894759 :=
  certified_prime (a:=11) (f:=[(2, 1), (137, 1), (1217, 1), (9851, 1)]) (.cons p2 (.cons p137 (.cons p1217 (.cons p9851 .nil)))) (by decide +kernel)
private theorem row14327 : Covered 14327 14328 :=
  one (certified_pair (j:=14327) (d:=165) p3284894429 p3284894759 (by decide +kernel))
private theorem p7604983 : Nat.Prime 7604983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p3285352657 : Nat.Prime 3285352657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (7604983, 1)]) (.cons p2 (.cons p3 (.cons p7604983 .nil))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p71399 : Nat.Prime 71399 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (1231, 1)]) (.cons p2 (.cons p29 (.cons p1231 .nil))) (by decide +kernel)
private theorem p3285353587 : Nat.Prime 3285353587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7669, 1), (71399, 1)]) (.cons p2 (.cons p3 (.cons p7669 (.cons p71399 .nil)))) (by decide +kernel)
private theorem row14328 : Covered 14328 14329 :=
  one (certified_pair (j:=14328) (d:=465) p3285352657 p3285353587 (by decide +kernel))
private theorem p410726429 : Nat.Prime 410726429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (389, 1), (5387, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p5387 .nil)))) (by decide +kernel)
private theorem p3285811433 : Nat.Prime 3285811433 :=
  certified_prime (a:=3) (f:=[(2, 3), (410726429, 1)]) (.cons p2 (.cons p410726429 .nil)) (by decide +kernel)
private theorem p42283 : Nat.Prime 42283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 6), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3285811931 : Nat.Prime 3285811931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (409, 1), (42283, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p409 (.cons p42283 .nil))))) (by decide +kernel)
private theorem row14329 : Covered 14329 14330 :=
  one (certified_pair (j:=14329) (d:=249) p3285811433 p3285811931 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p24007 : Nat.Prime 24007 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (4001, 1)]) (.cons p2 (.cons p3 (.cons p4001 .nil))) (by decide +kernel)
private theorem p3286270217 : Nat.Prime 3286270217 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (241, 1), (24007, 1)]) (.cons p2 (.cons p71 (.cons p241 (.cons p24007 .nil)))) (by decide +kernel)
private theorem p232409 : Nat.Prime 232409 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (139, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p139 .nil)))) (by decide +kernel)
private theorem p464819 : Nat.Prime 464819 :=
  certified_prime (a:=2) (f:=[(2, 1), (232409, 1)]) (.cons p2 (.cons p232409 .nil)) (by decide +kernel)
private theorem p3286270331 : Nat.Prime 3286270331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (101, 1), (464819, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p464819 .nil))))) (by decide +kernel)
private theorem row14330 : Covered 14330 14331 :=
  one (certified_pair (j:=14330) (d:=57) p3286270217 p3286270331 (by decide +kernel))
private theorem p414991 : Nat.Prime 414991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p24899461 : Nat.Prime 24899461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (414991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p414991 .nil)))) (by decide +kernel)
private theorem p3286728853 : Nat.Prime 3286728853 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (11, 1), (24899461, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p24899461 .nil)))) (by decide +kernel)
private theorem p78255451 : Nat.Prime 78255451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (7, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3286728943 : Nat.Prime 3286728943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (78255451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p78255451 .nil)))) (by decide +kernel)
private theorem row14331 : Covered 14331 14332 :=
  one (certified_pair (j:=14331) (d:=45) p3286728853 p3286728943 (by decide +kernel))
private theorem p400681 : Nat.Prime 400681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p234799067 : Nat.Prime 234799067 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1), (400681, 1)]) (.cons p2 (.cons p293 (.cons p400681 .nil))) (by decide +kernel)
private theorem p3287186939 : Nat.Prime 3287186939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (234799067, 1)]) (.cons p2 (.cons p7 (.cons p234799067 .nil))) (by decide +kernel)
private theorem p1204981 : Nat.Prime 1204981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p3287188169 : Nat.Prime 3287188169 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1), (1204981, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p1204981 .nil)))) (by decide +kernel)
private theorem row14332 : Covered 14332 14333 :=
  one (certified_pair (j:=14332) (d:=615) p3287186939 p3287188169 (by decide +kernel))
private theorem p596669 : Nat.Prime 596669 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (3469, 1)]) (.cons p2 (.cons p43 (.cons p3469 .nil))) (by decide +kernel)
private theorem p3287646191 : Nat.Prime 3287646191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (29, 1), (596669, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p596669 .nil))))) (by decide +kernel)
private theorem p9257 : Nat.Prime 9257 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (89, 1)]) (.cons p2 (.cons p13 (.cons p89 .nil))) (by decide +kernel)
private theorem p777589 : Nat.Prime 777589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (9257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9257 .nil)))) (by decide +kernel)
private theorem p3287646293 : Nat.Prime 3287646293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1), (777589, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p777589 .nil)))) (by decide +kernel)
private theorem row14333 : Covered 14333 14334 :=
  one (certified_pair (j:=14333) (d:=51) p3287646191 p3287646293 (by decide +kernel))
private theorem p334157 : Nat.Prime 334157 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (601, 1)]) (.cons p2 (.cons p139 (.cons p601 .nil))) (by decide +kernel)
private theorem p3288104881 : Nat.Prime 3288104881 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (41, 1), (334157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p334157 .nil))))) (by decide +kernel)
private theorem p9941 : Nat.Prime 9941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p55127 : Nat.Prime 55127 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (641, 1)]) (.cons p2 (.cons p43 (.cons p641 .nil))) (by decide +kernel)
private theorem p3288105043 : Nat.Prime 3288105043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9941, 1), (55127, 1)]) (.cons p2 (.cons p3 (.cons p9941 (.cons p55127 .nil)))) (by decide +kernel)
private theorem row14334 : Covered 14334 14335 :=
  one (certified_pair (j:=14334) (d:=81) p3288104881 p3288105043 (by decide +kernel))
private theorem p14323 : Nat.Prime 14323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p1174487 : Nat.Prime 1174487 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (14323, 1)]) (.cons p2 (.cons p41 (.cons p14323 .nil))) (by decide +kernel)
private theorem p65771273 : Nat.Prime 65771273 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1174487, 1)]) (.cons p2 (.cons p7 (.cons p1174487 .nil))) (by decide +kernel)
private theorem p3288563651 : Nat.Prime 3288563651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (65771273, 1)]) (.cons p2 (.cons p5 (.cons p65771273 .nil))) (by decide +kernel)
private theorem p3288563777 : Nat.Prime 3288563777 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (19, 1), (257, 1), (619, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p257 (.cons p619 .nil))))) (by decide +kernel)
private theorem row14335 : Covered 14335 14336 :=
  one (certified_pair (j:=14335) (d:=63) p3288563651 p3288563777 (by decide +kernel))

theorem block13824 : Covered 13824 14336 :=
  (join (join (join (join (join (join (join (join (join row13824 row13825) (join row13826 row13827)) (join (join row13828 row13829) (join row13830 row13831))) (join (join (join row13832 row13833) (join row13834 row13835)) (join (join row13836 row13837) (join row13838 row13839)))) (join (join (join (join row13840 row13841) (join row13842 row13843)) (join (join row13844 row13845) (join row13846 row13847))) (join (join (join row13848 row13849) (join row13850 row13851)) (join (join row13852 row13853) (join row13854 row13855))))) (join (join (join (join (join row13856 row13857) (join row13858 row13859)) (join (join row13860 row13861) (join row13862 row13863))) (join (join (join row13864 row13865) (join row13866 row13867)) (join (join row13868 row13869) (join row13870 row13871)))) (join (join (join (join row13872 row13873) (join row13874 row13875)) (join (join row13876 row13877) (join row13878 row13879))) (join (join (join row13880 row13881) (join row13882 row13883)) (join (join row13884 row13885) (join row13886 row13887)))))) (join (join (join (join (join (join row13888 row13889) (join row13890 row13891)) (join (join row13892 row13893) (join row13894 row13895))) (join (join (join row13896 row13897) (join row13898 row13899)) (join (join row13900 row13901) (join row13902 row13903)))) (join (join (join (join row13904 row13905) (join row13906 row13907)) (join (join row13908 row13909) (join row13910 row13911))) (join (join (join row13912 row13913) (join row13914 row13915)) (join (join row13916 row13917) (join row13918 row13919))))) (join (join (join (join (join row13920 row13921) (join row13922 row13923)) (join (join row13924 row13925) (join row13926 row13927))) (join (join (join row13928 row13929) (join row13930 row13931)) (join (join row13932 row13933) (join row13934 row13935)))) (join (join (join (join row13936 row13937) (join row13938 row13939)) (join (join row13940 row13941) (join row13942 row13943))) (join (join (join row13944 row13945) (join row13946 row13947)) (join (join row13948 row13949) (join row13950 row13951))))))) (join (join (join (join (join (join (join row13952 row13953) (join row13954 row13955)) (join (join row13956 row13957) (join row13958 row13959))) (join (join (join row13960 row13961) (join row13962 row13963)) (join (join row13964 row13965) (join row13966 row13967)))) (join (join (join (join row13968 row13969) (join row13970 row13971)) (join (join row13972 row13973) (join row13974 row13975))) (join (join (join row13976 row13977) (join row13978 row13979)) (join (join row13980 row13981) (join row13982 row13983))))) (join (join (join (join (join row13984 row13985) (join row13986 row13987)) (join (join row13988 row13989) (join row13990 row13991))) (join (join (join row13992 row13993) (join row13994 row13995)) (join (join row13996 row13997) (join row13998 row13999)))) (join (join (join (join row14000 row14001) (join row14002 row14003)) (join (join row14004 row14005) (join row14006 row14007))) (join (join (join row14008 row14009) (join row14010 row14011)) (join (join row14012 row14013) (join row14014 row14015)))))) (join (join (join (join (join (join row14016 row14017) (join row14018 row14019)) (join (join row14020 row14021) (join row14022 row14023))) (join (join (join row14024 row14025) (join row14026 row14027)) (join (join row14028 row14029) (join row14030 row14031)))) (join (join (join (join row14032 row14033) (join row14034 row14035)) (join (join row14036 row14037) (join row14038 row14039))) (join (join (join row14040 row14041) (join row14042 row14043)) (join (join row14044 row14045) (join row14046 row14047))))) (join (join (join (join (join row14048 row14049) (join row14050 row14051)) (join (join row14052 row14053) (join row14054 row14055))) (join (join (join row14056 row14057) (join row14058 row14059)) (join (join row14060 row14061) (join row14062 row14063)))) (join (join (join (join row14064 row14065) (join row14066 row14067)) (join (join row14068 row14069) (join row14070 row14071))) (join (join (join row14072 row14073) (join row14074 row14075)) (join (join row14076 row14077) (join row14078 row14079)))))))) (join (join (join (join (join (join (join (join row14080 row14081) (join row14082 row14083)) (join (join row14084 row14085) (join row14086 row14087))) (join (join (join row14088 row14089) (join row14090 row14091)) (join (join row14092 row14093) (join row14094 row14095)))) (join (join (join (join row14096 row14097) (join row14098 row14099)) (join (join row14100 row14101) (join row14102 row14103))) (join (join (join row14104 row14105) (join row14106 row14107)) (join (join row14108 row14109) (join row14110 row14111))))) (join (join (join (join (join row14112 row14113) (join row14114 row14115)) (join (join row14116 row14117) (join row14118 row14119))) (join (join (join row14120 row14121) (join row14122 row14123)) (join (join row14124 row14125) (join row14126 row14127)))) (join (join (join (join row14128 row14129) (join row14130 row14131)) (join (join row14132 row14133) (join row14134 row14135))) (join (join (join row14136 row14137) (join row14138 row14139)) (join (join row14140 row14141) (join row14142 row14143)))))) (join (join (join (join (join (join row14144 row14145) (join row14146 row14147)) (join (join row14148 row14149) (join row14150 row14151))) (join (join (join row14152 row14153) (join row14154 row14155)) (join (join row14156 row14157) (join row14158 row14159)))) (join (join (join (join row14160 row14161) (join row14162 row14163)) (join (join row14164 row14165) (join row14166 row14167))) (join (join (join row14168 row14169) (join row14170 row14171)) (join (join row14172 row14173) (join row14174 row14175))))) (join (join (join (join (join row14176 row14177) (join row14178 row14179)) (join (join row14180 row14181) (join row14182 row14183))) (join (join (join row14184 row14185) (join row14186 row14187)) (join (join row14188 row14189) (join row14190 row14191)))) (join (join (join (join row14192 row14193) (join row14194 row14195)) (join (join row14196 row14197) (join row14198 row14199))) (join (join (join row14200 row14201) (join row14202 row14203)) (join (join row14204 row14205) (join row14206 row14207))))))) (join (join (join (join (join (join (join row14208 row14209) (join row14210 row14211)) (join (join row14212 row14213) (join row14214 row14215))) (join (join (join row14216 row14217) (join row14218 row14219)) (join (join row14220 row14221) (join row14222 row14223)))) (join (join (join (join row14224 row14225) (join row14226 row14227)) (join (join row14228 row14229) (join row14230 row14231))) (join (join (join row14232 row14233) (join row14234 row14235)) (join (join row14236 row14237) (join row14238 row14239))))) (join (join (join (join (join row14240 row14241) (join row14242 row14243)) (join (join row14244 row14245) (join row14246 row14247))) (join (join (join row14248 row14249) (join row14250 row14251)) (join (join row14252 row14253) (join row14254 row14255)))) (join (join (join (join row14256 row14257) (join row14258 row14259)) (join (join row14260 row14261) (join row14262 row14263))) (join (join (join row14264 row14265) (join row14266 row14267)) (join (join row14268 row14269) (join row14270 row14271)))))) (join (join (join (join (join (join row14272 row14273) (join row14274 row14275)) (join (join row14276 row14277) (join row14278 row14279))) (join (join (join row14280 row14281) (join row14282 row14283)) (join (join row14284 row14285) (join row14286 row14287)))) (join (join (join (join row14288 row14289) (join row14290 row14291)) (join (join row14292 row14293) (join row14294 row14295))) (join (join (join row14296 row14297) (join row14298 row14299)) (join (join row14300 row14301) (join row14302 row14303))))) (join (join (join (join (join row14304 row14305) (join row14306 row14307)) (join (join row14308 row14309) (join row14310 row14311))) (join (join (join row14312 row14313) (join row14314 row14315)) (join (join row14316 row14317) (join row14318 row14319)))) (join (join (join (join row14320 row14321) (join row14322 row14323)) (join (join row14324 row14325) (join row14326 row14327))) (join (join (join row14328 row14329) (join row14330 row14331)) (join (join row14332 row14333) (join row14334 row14335)))))))))

end Erdos470PrimePairs.Finite
