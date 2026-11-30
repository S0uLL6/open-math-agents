module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p214031 : Nat.Prime 214031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (1259, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p4031487917 : Nat.Prime 4031487917 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (277, 1), (214031, 1)]) (.cons p2 (.cons p17 (.cons p277 (.cons p214031 .nil)))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p40314881 : Nat.Prime 40314881 :=
  certified_prime (a:=3) (f:=[(2, 11), (5, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p127 .nil)))) (by decide +kernel)
private theorem p80629763 : Nat.Prime 80629763 :=
  certified_prime (a:=2) (f:=[(2, 1), (40314881, 1)]) (.cons p2 (.cons p40314881 .nil)) (by decide +kernel)
private theorem p4031488151 : Nat.Prime 4031488151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (80629763, 1)]) (.cons p2 (.cons p5 (.cons p80629763 .nil))) (by decide +kernel)
private theorem row15872 : Covered 15872 15873 :=
  one (certified_pair (j:=15872) (d:=117) p4031487917 p4031488151 (by decide +kernel))
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3952937 : Nat.Prime 3952937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (191, 1), (199, 1)]) (.cons p2 (.cons p13 (.cons p191 (.cons p199 .nil)))) (by decide +kernel)
private theorem p4031995741 : Nat.Prime 4031995741 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (3952937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3952937 .nil))))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p15137 : Nat.Prime 15137 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p90823 : Nat.Prime 90823 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (15137, 1)]) (.cons p2 (.cons p3 (.cons p15137 .nil))) (by decide +kernel)
private theorem p4031996263 : Nat.Prime 4031996263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (151, 1), (90823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 (.cons p90823 .nil))))) (by decide +kernel)
private theorem row15873 : Covered 15873 15874 :=
  one (certified_pair (j:=15873) (d:=261) p4031995741 p4031996263 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p34739 : Nat.Prime 34739 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (1579, 1)]) (.cons p2 (.cons p11 (.cons p1579 .nil))) (by decide +kernel)
private theorem p201625157 : Nat.Prime 201625157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1451, 1), (34739, 1)]) (.cons p2 (.cons p1451 (.cons p34739 .nil))) (by decide +kernel)
private theorem p4032503141 : Nat.Prime 4032503141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (201625157, 1)]) (.cons p2 (.cons p5 (.cons p201625157 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p25933 : Nat.Prime 25933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p155599 : Nat.Prime 155599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (25933, 1)]) (.cons p2 (.cons p3 (.cons p25933 .nil))) (by decide +kernel)
private theorem p3423179 : Nat.Prime 3423179 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (155599, 1)]) (.cons p2 (.cons p11 (.cons p155599 .nil))) (by decide +kernel)
private theorem p4032504863 : Nat.Prime 4032504863 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (31, 1), (3423179, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p3423179 .nil)))) (by decide +kernel)
private theorem row15874 : Covered 15874 15875 :=
  one (certified_pair (j:=15874) (d:=861) p4032503141 p4032504863 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p27250081 : Nat.Prime 27250081 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1), (13, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p397 .nil)))))) (by decide +kernel)
private theorem p4033011989 : Nat.Prime 4033011989 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (27250081, 1)]) (.cons p2 (.cons p37 (.cons p27250081 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p135281 : Nat.Prime 135281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p89 .nil)))) (by decide +kernel)
private theorem p270563 : Nat.Prime 270563 :=
  certified_prime (a:=2) (f:=[(2, 1), (135281, 1)]) (.cons p2 (.cons p135281 .nil)) (by decide +kernel)
private theorem p4033012079 : Nat.Prime 4033012079 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (257, 1), (270563, 1)]) (.cons p2 (.cons p29 (.cons p257 (.cons p270563 .nil)))) (by decide +kernel)
private theorem row15875 : Covered 15875 15876 :=
  one (certified_pair (j:=15875) (d:=45) p4033011989 p4033012079 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p4033520047 : Nat.Prime 4033520047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (191, 1), (317, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p317 (.cons p3701 .nil))))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p4033520149 : Nat.Prime 4033520149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (109, 1), (601, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p601 (.cons p733 .nil)))))) (by decide +kernel)
private theorem row15876 : Covered 15876 15877 :=
  one (certified_pair (j:=15876) (d:=51) p4033520047 p4033520149 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4034028041 : Nat.Prime 4034028041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (3583, 1), (4021, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3583 (.cons p4021 .nil))))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p41177 : Nat.Prime 41177 :=
  certified_prime (a:=3) (f:=[(2, 3), (5147, 1)]) (.cons p2 (.cons p5147 .nil)) (by decide +kernel)
private theorem p504253543 : Nat.Prime 504253543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (157, 1), (41177, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p157 (.cons p41177 .nil))))) (by decide +kernel)
private theorem p2017014173 : Nat.Prime 2017014173 :=
  certified_prime (a:=2) (f:=[(2, 2), (504253543, 1)]) (.cons p2 (.cons p504253543 .nil)) (by decide +kernel)
private theorem p4034028347 : Nat.Prime 4034028347 :=
  certified_prime (a:=2) (f:=[(2, 1), (2017014173, 1)]) (.cons p2 (.cons p2017014173 .nil)) (by decide +kernel)
private theorem row15877 : Covered 15877 15878 :=
  one (certified_pair (j:=15877) (d:=153) p4034028041 p4034028347 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p4034536211 : Nat.Prime 4034536211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (83, 1), (1511, 1), (3217, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p1511 (.cons p3217 .nil))))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p574393 : Nat.Prime 574393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p263 .nil))))) (by decide +kernel)
private theorem p4034536433 : Nat.Prime 4034536433 :=
  certified_prime (a:=3) (f:=[(2, 4), (439, 1), (574393, 1)]) (.cons p2 (.cons p439 (.cons p574393 .nil))) (by decide +kernel)
private theorem row15878 : Covered 15878 15879 :=
  one (certified_pair (j:=15878) (d:=111) p4034536211 p4034536433 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p621541 : Nat.Prime 621541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p4035044173 : Nat.Prime 4035044173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (541, 1), (621541, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p621541 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4035044791 : Nat.Prime 4035044791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (23, 1), (281, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p281 (.cons p991 .nil))))))) (by decide +kernel)
private theorem row15879 : Covered 15879 15880 :=
  one (certified_pair (j:=15879) (d:=309) p4035044173 p4035044791 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p4035552569 : Nat.Prime 4035552569 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1), (659, 1), (1559, 1)]) (.cons p2 (.cons p491 (.cons p659 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p95507 : Nat.Prime 95507 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (53, 2)]) (.cons p2 (.cons p17 (.cons p53 .nil))) (by decide +kernel)
private theorem p4035552779 : Nat.Prime 4035552779 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (571, 1), (95507, 1)]) (.cons p2 (.cons p37 (.cons p571 (.cons p95507 .nil)))) (by decide +kernel)
private theorem row15880 : Covered 15880 15881 :=
  one (certified_pair (j:=15880) (d:=105) p4035552569 p4035552779 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p12853697 : Nat.Prime 12853697 :=
  certified_prime (a:=3) (f:=[(2, 6), (107, 1), (1877, 1)]) (.cons p2 (.cons p107 (.cons p1877 .nil))) (by decide +kernel)
private theorem p4036060859 : Nat.Prime 4036060859 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (12853697, 1)]) (.cons p2 (.cons p157 (.cons p12853697 .nil))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p4036060937 : Nat.Prime 4036060937 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (173, 1), (269, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p173 (.cons p269 (.cons p293 .nil))))) (by decide +kernel)
private theorem row15881 : Covered 15881 15882 :=
  one (certified_pair (j:=15881) (d:=39) p4036060859 p4036060937 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p4036569151 : Nat.Prime 4036569151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (47, 1), (337, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p337 (.cons p1699 .nil)))))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10589 : Nat.Prime 10589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1)]) (.cons p2 (.cons p2647 .nil)) (by decide +kernel)
private theorem p4036569157 : Nat.Prime 4036569157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (10589, 2)]) (.cons p2 (.cons p3 (.cons p10589 .nil))) (by decide +kernel)
private theorem row15882 : Covered 15882 15883 :=
  one (certified_pair (j:=15882) (d:=3) p4036569151 p4036569157 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5530243 : Nat.Prime 5530243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (37, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p859 .nil))))) (by decide +kernel)
private theorem p4037077391 : Nat.Prime 4037077391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (73, 1), (5530243, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p5530243 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p144181339 : Nat.Prime 144181339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (101, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p101 (.cons p829 .nil)))))) (by decide +kernel)
private theorem p4037077493 : Nat.Prime 4037077493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (144181339, 1)]) (.cons p2 (.cons p7 (.cons p144181339 .nil))) (by decide +kernel)
private theorem row15883 : Covered 15883 15884 :=
  one (certified_pair (j:=15883) (d:=51) p4037077391 p4037077493 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p464197 : Nat.Prime 464197 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (101, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p383 .nil)))) (by decide +kernel)
private theorem p4037585507 : Nat.Prime 4037585507 :=
  certified_prime (a:=2) (f:=[(2, 1), (4349, 1), (464197, 1)]) (.cons p2 (.cons p4349 (.cons p464197 .nil))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p4037586017 : Nat.Prime 4037586017 :=
  certified_prime (a:=5) (f:=[(2, 5), (29, 1), (827, 1), (5261, 1)]) (.cons p2 (.cons p29 (.cons p827 (.cons p5261 .nil)))) (by decide +kernel)
private theorem row15884 : Covered 15884 15885 :=
  one (certified_pair (j:=15884) (d:=255) p4037585507 p4037586017 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p17047 : Nat.Prime 17047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p6409673 : Nat.Prime 6409673 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (17047, 1)]) (.cons p2 (.cons p47 (.cons p17047 .nil))) (by decide +kernel)
private theorem p4038093991 : Nat.Prime 4038093991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (6409673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6409673 .nil))))) (by decide +kernel)
private theorem p250751 : Nat.Prime 250751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (17, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p30591623 : Nat.Prime 30591623 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (250751, 1)]) (.cons p2 (.cons p61 (.cons p250751 .nil))) (by decide +kernel)
private theorem p4038094237 : Nat.Prime 4038094237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (30591623, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p30591623 .nil)))) (by decide +kernel)
private theorem row15885 : Covered 15885 15886 :=
  one (certified_pair (j:=15885) (d:=123) p4038093991 p4038094237 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p2367293 : Nat.Prime 2367293 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1), (1447, 1)]) (.cons p2 (.cons p409 (.cons p1447 .nil))) (by decide +kernel)
private theorem p4038601859 : Nat.Prime 4038601859 :=
  certified_prime (a:=2) (f:=[(2, 1), (853, 1), (2367293, 1)]) (.cons p2 (.cons p853 (.cons p2367293 .nil))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p31551587 : Nat.Prime 31551587 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (673, 1), (2131, 1)]) (.cons p2 (.cons p11 (.cons p673 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p4038603137 : Nat.Prime 4038603137 :=
  certified_prime (a:=3) (f:=[(2, 7), (31551587, 1)]) (.cons p2 (.cons p31551587 .nil)) (by decide +kernel)
private theorem row15886 : Covered 15886 15887 :=
  one (certified_pair (j:=15886) (d:=639) p4038601859 p4038603137 (by decide +kernel))
private theorem p14431 : Nat.Prime 14431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p86587 : Nat.Prime 86587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14431, 1)]) (.cons p2 (.cons p3 (.cons p14431 .nil))) (by decide +kernel)
private theorem p4039110377 : Nat.Prime 4039110377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 3), (17, 1), (86587, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p86587 .nil)))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p138563 : Nat.Prime 138563 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2389, 1)]) (.cons p2 (.cons p29 (.cons p2389 .nil))) (by decide +kernel)
private theorem p4039111451 : Nat.Prime 4039111451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (53, 1), (138563, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p138563 .nil))))) (by decide +kernel)
private theorem row15887 : Covered 15887 15888 :=
  one (certified_pair (j:=15887) (d:=537) p4039110377 p4039111451 (by decide +kernel))
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p4039619167 : Nat.Prime 4039619167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (3517, 1), (5801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3517 (.cons p5801 .nil))))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p378667 : Nat.Prime 378667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (109, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p193 .nil)))) (by decide +kernel)
private theorem p4039619557 : Nat.Prime 4039619557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (127, 1), (378667, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p378667 .nil))))) (by decide +kernel)
private theorem row15888 : Covered 15888 15889 :=
  one (certified_pair (j:=15888) (d:=195) p4039619167 p4039619557 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p36209 : Nat.Prime 36209 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (73, 1)]) (.cons p2 (.cons p31 (.cons p73 .nil))) (by decide +kernel)
private theorem p4040127803 : Nat.Prime 4040127803 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1187, 1), (36209, 1)]) (.cons p2 (.cons p47 (.cons p1187 (.cons p36209 .nil)))) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p25169 : Nat.Prime 25169 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (13, 1)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p4040127881 : Nat.Prime 4040127881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4013, 1), (25169, 1)]) (.cons p2 (.cons p5 (.cons p4013 (.cons p25169 .nil)))) (by decide +kernel)
private theorem row15889 : Covered 15889 15890 :=
  one (certified_pair (j:=15889) (d:=39) p4040127803 p4040127881 (by decide +kernel))
private theorem p50513 : Nat.Prime 50513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p20003149 : Nat.Prime 20003149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (50513, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p50513 .nil)))) (by decide +kernel)
private theorem p4040636099 : Nat.Prime 4040636099 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (20003149, 1)]) (.cons p2 (.cons p101 (.cons p20003149 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p7883 : Nat.Prime 7883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p563 .nil))) (by decide +kernel)
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4040636609 : Nat.Prime 4040636609 :=
  certified_prime (a:=3) (f:=[(2, 6), (7883, 1), (8009, 1)]) (.cons p2 (.cons p7883 (.cons p8009 .nil))) (by decide +kernel)
private theorem row15890 : Covered 15890 15891 :=
  one (certified_pair (j:=15890) (d:=255) p4040636099 p4040636609 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p63853 : Nat.Prime 63853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p313 .nil)))) (by decide +kernel)
private theorem p255413 : Nat.Prime 255413 :=
  certified_prime (a:=2) (f:=[(2, 2), (63853, 1)]) (.cons p2 (.cons p63853 .nil)) (by decide +kernel)
private theorem p4041144487 : Nat.Prime 4041144487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (293, 1), (255413, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p255413 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p9354503 : Nat.Prime 9354503 :=
  certified_prime (a:=5) (f:=[(2, 1), (883, 1), (5297, 1)]) (.cons p2 (.cons p883 (.cons p5297 .nil))) (by decide +kernel)
private theorem p336762109 : Nat.Prime 336762109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (9354503, 1)]) (.cons p2 (.cons p3 (.cons p9354503 .nil))) (by decide +kernel)
private theorem p4041145309 : Nat.Prime 4041145309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (336762109, 1)]) (.cons p2 (.cons p3 (.cons p336762109 .nil))) (by decide +kernel)
private theorem row15891 : Covered 15891 15892 :=
  one (certified_pair (j:=15891) (d:=411) p4041144487 p4041145309 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p4107371 : Nat.Prime 4107371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (37, 1), (653, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p653 .nil))))) (by decide +kernel)
private theorem p1010413267 : Nat.Prime 1010413267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (4107371, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p4107371 .nil)))) (by decide +kernel)
private theorem p4041653069 : Nat.Prime 4041653069 :=
  certified_prime (a:=2) (f:=[(2, 2), (1010413267, 1)]) (.cons p2 (.cons p1010413267 .nil)) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p9403 : Nat.Prime 9403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p214913 : Nat.Prime 214913 :=
  certified_prime (a:=6) (f:=[(2, 7), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p4041653879 : Nat.Prime 4041653879 :=
  certified_prime (a:=7) (f:=[(2, 1), (9403, 1), (214913, 1)]) (.cons p2 (.cons p9403 (.cons p214913 .nil))) (by decide +kernel)
private theorem row15892 : Covered 15892 15893 :=
  one (certified_pair (j:=15892) (d:=405) p4041653069 p4041653879 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13487 : Nat.Prime 13487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p11 (.cons p613 .nil))) (by decide +kernel)
private theorem p4042161797 : Nat.Prime 4042161797 :=
  certified_prime (a:=3) (f:=[(2, 2), (31, 1), (2417, 1), (13487, 1)]) (.cons p2 (.cons p31 (.cons p2417 (.cons p13487 .nil)))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4481333 : Nat.Prime 4481333 :=
  certified_prime (a:=2) (f:=[(2, 2), (467, 1), (2399, 1)]) (.cons p2 (.cons p467 (.cons p2399 .nil))) (by decide +kernel)
private theorem p4042162367 : Nat.Prime 4042162367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (4481333, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p4481333 .nil)))) (by decide +kernel)
private theorem row15893 : Covered 15893 15894 :=
  one (certified_pair (j:=15893) (d:=285) p4042161797 p4042162367 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p4042670011 : Nat.Prime 4042670011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (1571, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1571 (.cons p2767 .nil)))))) (by decide +kernel)
private theorem p1574249 : Nat.Prime 1574249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (15137, 1)]) (.cons p2 (.cons p13 (.cons p15137 .nil))) (by decide +kernel)
private theorem p4042671433 : Nat.Prime 4042671433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (107, 1), (1574249, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1574249 .nil)))) (by decide +kernel)
private theorem row15894 : Covered 15894 15895 :=
  one (certified_pair (j:=15894) (d:=711) p4042670011 p4042671433 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p10314233 : Nat.Prime 10314233 :=
  certified_prime (a:=3) (f:=[(2, 3), (547, 1), (2357, 1)]) (.cons p2 (.cons p547 (.cons p2357 .nil))) (by decide +kernel)
private theorem p4043179337 : Nat.Prime 4043179337 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (10314233, 1)]) (.cons p2 (.cons p7 (.cons p10314233 .nil))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p145177 : Nat.Prime 145177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p263 .nil)))) (by decide +kernel)
private theorem p4043179451 : Nat.Prime 4043179451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (557, 1), (145177, 1)]) (.cons p2 (.cons p5 (.cons p557 (.cons p145177 .nil)))) (by decide +kernel)
private theorem row15895 : Covered 15895 15896 :=
  one (certified_pair (j:=15895) (d:=57) p4043179337 p4043179451 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p133649 : Nat.Prime 133649 :=
  certified_prime (a:=3) (f:=[(2, 4), (8353, 1)]) (.cons p2 (.cons p8353 .nil)) (by decide +kernel)
private theorem p1069193 : Nat.Prime 1069193 :=
  certified_prime (a:=3) (f:=[(2, 3), (133649, 1)]) (.cons p2 (.cons p133649 .nil)) (by decide +kernel)
private theorem p4043687927 : Nat.Prime 4043687927 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (61, 1), (1069193, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p1069193 .nil)))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p279029 : Nat.Prime 279029 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (883, 1)]) (.cons p2 (.cons p79 (.cons p883 .nil))) (by decide +kernel)
private theorem p4043688269 : Nat.Prime 4043688269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3623, 1), (279029, 1)]) (.cons p2 (.cons p3623 (.cons p279029 .nil))) (by decide +kernel)
private theorem row15896 : Covered 15896 15897 :=
  one (certified_pair (j:=15896) (d:=171) p4043687927 p4043688269 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p44089 : Nat.Prime 44089 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 .nil)))) (by decide +kernel)
private theorem p25924333 : Nat.Prime 25924333 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 2), (44089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p44089 .nil)))) (by decide +kernel)
private theorem p4044195949 : Nat.Prime 4044195949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (25924333, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p25924333 .nil)))) (by decide +kernel)
private theorem p35771 : Nat.Prime 35771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4044197719 : Nat.Prime 4044197719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (571, 1), (35771, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p571 (.cons p35771 .nil))))) (by decide +kernel)
private theorem row15897 : Covered 15897 15898 :=
  one (certified_pair (j:=15897) (d:=885) p4044195949 p4044197719 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p160453 : Nat.Prime 160453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4457, 1)]) (.cons p2 (.cons p3 (.cons p4457 .nil))) (by decide +kernel)
private theorem p641813 : Nat.Prime 641813 :=
  certified_prime (a:=2) (f:=[(2, 2), (160453, 1)]) (.cons p2 (.cons p160453 .nil)) (by decide +kernel)
private theorem p4044705527 : Nat.Prime 4044705527 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (137, 1), (641813, 1)]) (.cons p2 (.cons p23 (.cons p137 (.cons p641813 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p91925129 : Nat.Prime 91925129 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (193, 1), (2053, 1)]) (.cons p2 (.cons p29 (.cons p193 (.cons p2053 .nil)))) (by decide +kernel)
private theorem p4044705677 : Nat.Prime 4044705677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (91925129, 1)]) (.cons p2 (.cons p11 (.cons p91925129 .nil))) (by decide +kernel)
private theorem row15898 : Covered 15898 15899 :=
  one (certified_pair (j:=15898) (d:=75) p4044705527 p4044705677 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p496711 : Nat.Prime 496711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (5519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5519 .nil)))) (by decide +kernel)
private theorem p2022607193 : Nat.Prime 2022607193 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1), (496711, 1)]) (.cons p2 (.cons p509 (.cons p496711 .nil))) (by decide +kernel)
private theorem p4045214387 : Nat.Prime 4045214387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2022607193, 1)]) (.cons p2 (.cons p2022607193 .nil)) (by decide +kernel)
private theorem p15901 : Nat.Prime 15901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p252825901 : Nat.Prime 252825901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (53, 1), (15901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p15901 .nil))))) (by decide +kernel)
private theorem p4045214417 : Nat.Prime 4045214417 :=
  certified_prime (a:=3) (f:=[(2, 4), (252825901, 1)]) (.cons p2 (.cons p252825901 .nil)) (by decide +kernel)
private theorem row15899 : Covered 15899 15900 :=
  one (certified_pair (j:=15899) (d:=15) p4045214387 p4045214417 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p337143563 : Nat.Prime 337143563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (337, 1), (3761, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p337 (.cons p3761 .nil))))) (by decide +kernel)
private theorem p4045722757 : Nat.Prime 4045722757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (337143563, 1)]) (.cons p2 (.cons p3 (.cons p337143563 .nil))) (by decide +kernel)
private theorem p20089 : Nat.Prime 20089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p4045723711 : Nat.Prime 4045723711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (137, 1), (20089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p137 (.cons p20089 .nil)))))) (by decide +kernel)
private theorem row15900 : Covered 15900 15901 :=
  one (certified_pair (j:=15900) (d:=477) p4045722757 p4045723711 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p289016573 : Nat.Prime 289016573 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (911, 1), (6101, 1)]) (.cons p2 (.cons p13 (.cons p911 (.cons p6101 .nil)))) (by decide +kernel)
private theorem p4046232023 : Nat.Prime 4046232023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (289016573, 1)]) (.cons p2 (.cons p7 (.cons p289016573 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p50753 : Nat.Prime 50753 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p61 .nil))) (by decide +kernel)
private theorem p4046232173 : Nat.Prime 4046232173 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1049, 1), (50753, 1)]) (.cons p2 (.cons p19 (.cons p1049 (.cons p50753 .nil)))) (by decide +kernel)
private theorem row15901 : Covered 15901 15902 :=
  one (certified_pair (j:=15901) (d:=75) p4046232023 p4046232173 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4046739461 : Nat.Prime 4046739461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (43, 1), (211, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 (.cons p211 (.cons p769 .nil)))))) (by decide +kernel)
private theorem p1525921 : Nat.Prime 1525921 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p119021839 : Nat.Prime 119021839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (1525921, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1525921 .nil)))) (by decide +kernel)
private theorem p4046742527 : Nat.Prime 4046742527 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (119021839, 1)]) (.cons p2 (.cons p17 (.cons p119021839 .nil))) (by decide +kernel)
private theorem row15902 : Covered 15902 15903 :=
  one (certified_pair (j:=15902) (d:=1533) p4046739461 p4046742527 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4047249097 : Nat.Prime 4047249097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (23, 1), (43, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p43 (.cons p5167 .nil)))))) (by decide +kernel)
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p26627 : Nat.Prime 26627 :=
  certified_prime (a:=2) (f:=[(2, 1), (13313, 1)]) (.cons p2 (.cons p13313 .nil)) (by decide +kernel)
private theorem p4047250747 : Nat.Prime 4047250747 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (47, 1), (26627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 (.cons p26627 .nil)))))) (by decide +kernel)
private theorem row15903 : Covered 15903 15904 :=
  one (certified_pair (j:=15903) (d:=825) p4047249097 p4047250747 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p4047758681 : Nat.Prime 4047758681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (457, 1), (4519, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p457 (.cons p4519 .nil))))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p101193977 : Nat.Prime 101193977 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (601, 1), (1619, 1)]) (.cons p2 (.cons p13 (.cons p601 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p2023879541 : Nat.Prime 2023879541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (101193977, 1)]) (.cons p2 (.cons p5 (.cons p101193977 .nil))) (by decide +kernel)
private theorem p4047759083 : Nat.Prime 4047759083 :=
  certified_prime (a:=2) (f:=[(2, 1), (2023879541, 1)]) (.cons p2 (.cons p2023879541 .nil)) (by decide +kernel)
private theorem row15904 : Covered 15904 15905 :=
  one (certified_pair (j:=15904) (d:=201) p4047758681 p4047759083 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4048267841 : Nat.Prime 4048267841 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (41, 1), (97, 1), (3181, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p97 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p14033 : Nat.Prime 14033 :=
  certified_prime (a:=3) (f:=[(2, 4), (877, 1)]) (.cons p2 (.cons p877 .nil)) (by decide +kernel)
private theorem p144241 : Nat.Prime 144241 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p601 .nil)))) (by decide +kernel)
private theorem p4048267907 : Nat.Prime 4048267907 :=
  certified_prime (a:=2) (f:=[(2, 1), (14033, 1), (144241, 1)]) (.cons p2 (.cons p14033 (.cons p144241 .nil))) (by decide +kernel)
private theorem row15905 : Covered 15905 15906 :=
  one (certified_pair (j:=15905) (d:=33) p4048267841 p4048267907 (by decide +kernel))
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p17707 : Nat.Prime 17707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4048776379 : Nat.Prime 4048776379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (12703, 1), (17707, 1)]) (.cons p2 (.cons p3 (.cons p12703 (.cons p17707 .nil)))) (by decide +kernel)
private theorem p33287 : Nat.Prime 33287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p466019 : Nat.Prime 466019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (33287, 1)]) (.cons p2 (.cons p7 (.cons p33287 .nil))) (by decide +kernel)
private theorem p932039 : Nat.Prime 932039 :=
  certified_prime (a:=11) (f:=[(2, 1), (466019, 1)]) (.cons p2 (.cons p466019 .nil)) (by decide +kernel)
private theorem p4048777417 : Nat.Prime 4048777417 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (181, 1), (932039, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p932039 .nil)))) (by decide +kernel)
private theorem row15906 : Covered 15906 15907 :=
  one (certified_pair (j:=15906) (d:=519) p4048776379 p4048777417 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p4049285897 : Nat.Prime 4049285897 :=
  certified_prime (a:=6) (f:=[(2, 3), (17, 1), (61, 1), (479, 1), (1019, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p479 (.cons p1019 .nil))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p751259 : Nat.Prime 751259 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (2521, 1)]) (.cons p2 (.cons p149 (.cons p2521 .nil))) (by decide +kernel)
private theorem p4049286011 : Nat.Prime 4049286011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (11, 1), (751259, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p751259 .nil))))) (by decide +kernel)
private theorem row15907 : Covered 15907 15908 :=
  one (certified_pair (j:=15907) (d:=57) p4049285897 p4049286011 (by decide +kernel))
private theorem p15973 : Nat.Prime 15973 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4049794421 : Nat.Prime 4049794421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (1811, 1), (15973, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1811 (.cons p15973 .nil))))) (by decide +kernel)
private theorem p3068027 : Nat.Prime 3068027 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1), (313, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p313 .nil)))) (by decide +kernel)
private theorem p184081621 : Nat.Prime 184081621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3068027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3068027 .nil)))) (by decide +kernel)
private theorem p4049795663 : Nat.Prime 4049795663 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (184081621, 1)]) (.cons p2 (.cons p11 (.cons p184081621 .nil))) (by decide +kernel)
private theorem row15908 : Covered 15908 15909 :=
  one (certified_pair (j:=15908) (d:=621) p4049794421 p4049795663 (by decide +kernel))
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p4050304057 : Nat.Prime 4050304057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (71, 1), (359, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p359 (.cons p2207 .nil))))) (by decide +kernel)
private theorem p14011 : Nat.Prime 14011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 .nil)))) (by decide +kernel)
private theorem p924727 : Nat.Prime 924727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (14011, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14011 .nil)))) (by decide +kernel)
private theorem p675050711 : Nat.Prime 675050711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (73, 1), (924727, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p924727 .nil)))) (by decide +kernel)
private theorem p4050304267 : Nat.Prime 4050304267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (675050711, 1)]) (.cons p2 (.cons p3 (.cons p675050711 .nil))) (by decide +kernel)
private theorem row15909 : Covered 15909 15910 :=
  one (certified_pair (j:=15909) (d:=105) p4050304057 p4050304267 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p101270317 : Nat.Prime 101270317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (379, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p4050812681 : Nat.Prime 4050812681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (101270317, 1)]) (.cons p2 (.cons p5 (.cons p101270317 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p4050813947 : Nat.Prime 4050813947 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (37, 1), (61, 1), (73, 1), (647, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p61 (.cons p73 (.cons p647 .nil)))))) (by decide +kernel)
private theorem row15910 : Covered 15910 15911 :=
  one (certified_pair (j:=15910) (d:=633) p4050812681 p4050813947 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4051321943 : Nat.Prime 4051321943 :=
  certified_prime (a:=5) (f:=[(2, 1), (197, 1), (1231, 1), (8353, 1)]) (.cons p2 (.cons p197 (.cons p1231 (.cons p8353 .nil)))) (by decide +kernel)
private theorem p2371969 : Nat.Prime 2371969 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4051323053 : Nat.Prime 4051323053 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1), (2371969, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p2371969 .nil)))) (by decide +kernel)
private theorem row15911 : Covered 15911 15912 :=
  one (certified_pair (j:=15911) (d:=555) p4051321943 p4051323053 (by decide +kernel))
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p4051831141 : Nat.Prime 4051831141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (101, 1), (10613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 (.cons p10613 .nil)))))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p136951 : Nat.Prime 136951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 .nil))))) (by decide +kernel)
private theorem p4051832287 : Nat.Prime 4051832287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4931, 1), (136951, 1)]) (.cons p2 (.cons p3 (.cons p4931 (.cons p136951 .nil)))) (by decide +kernel)
private theorem row15912 : Covered 15912 15913 :=
  one (certified_pair (j:=15912) (d:=573) p4051831141 p4051832287 (by decide +kernel))
private theorem p4052340377 : Nat.Prime 4052340377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (23, 1), (47, 1), (73, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 (.cons p73 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p881327 : Nat.Prime 881327 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (4363, 1)]) (.cons p2 (.cons p101 (.cons p4363 .nil))) (by decide +kernel)
private theorem p4052341547 : Nat.Prime 4052341547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (19, 1), (881327, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p881327 .nil)))) (by decide +kernel)
private theorem row15913 : Covered 15913 15914 :=
  one (certified_pair (j:=15913) (d:=585) p4052340377 p4052341547 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p4052850161 : Nat.Prime 4052850161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (83, 1), (467, 1), (1307, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p467 (.cons p1307 .nil))))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p15467 : Nat.Prime 15467 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3186203 : Nat.Prime 3186203 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (15467, 1)]) (.cons p2 (.cons p103 (.cons p15467 .nil))) (by decide +kernel)
private theorem p38234437 : Nat.Prime 38234437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3186203, 1)]) (.cons p2 (.cons p3 (.cons p3186203 .nil))) (by decide +kernel)
private theorem p4052850323 : Nat.Prime 4052850323 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (38234437, 1)]) (.cons p2 (.cons p53 (.cons p38234437 .nil))) (by decide +kernel)
private theorem row15914 : Covered 15914 15915 :=
  one (certified_pair (j:=15914) (d:=81) p4052850161 p4052850323 (by decide +kernel))
private theorem p25983073 : Nat.Prime 25983073 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (17, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p61 .nil))))) (by decide +kernel)
private theorem p4053359389 : Nat.Prime 4053359389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (25983073, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p25983073 .nil)))) (by decide +kernel)
private theorem p1316881 : Nat.Prime 1316881 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p59 .nil))))) (by decide +kernel)
private theorem p4053359719 : Nat.Prime 4053359719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (1316881, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1316881 .nil)))) (by decide +kernel)
private theorem row15915 : Covered 15915 15916 :=
  one (certified_pair (j:=15915) (d:=165) p4053359389 p4053359719 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p1352191 : Nat.Prime 1352191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p4053868619 : Nat.Prime 4053868619 :=
  certified_prime (a:=2) (f:=[(2, 1), (1499, 1), (1352191, 1)]) (.cons p2 (.cons p1499 (.cons p1352191 .nil))) (by decide +kernel)
private theorem p5170751 : Nat.Prime 5170751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (13, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p10341503 : Nat.Prime 10341503 :=
  certified_prime (a:=5) (f:=[(2, 1), (5170751, 1)]) (.cons p2 (.cons p5170751 .nil)) (by decide +kernel)
private theorem p4053869177 : Nat.Prime 4053869177 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (10341503, 1)]) (.cons p2 (.cons p7 (.cons p10341503 .nil))) (by decide +kernel)
private theorem row15916 : Covered 15916 15917 :=
  one (certified_pair (j:=15916) (d:=279) p4053868619 p4053869177 (by decide +kernel))
private theorem p75377 : Nat.Prime 75377 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (673, 1)]) (.cons p2 (.cons p7 (.cons p673 .nil))) (by decide +kernel)
private theorem p2027189039 : Nat.Prime 2027189039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (113, 1), (75377, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p113 (.cons p75377 .nil))))) (by decide +kernel)
private theorem p4054378079 : Nat.Prime 4054378079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2027189039, 1)]) (.cons p2 (.cons p2027189039 .nil)) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p104851 : Nat.Prime 104851 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p4054378469 : Nat.Prime 4054378469 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1381, 1), (104851, 1)]) (.cons p2 (.cons p7 (.cons p1381 (.cons p104851 .nil)))) (by decide +kernel)
private theorem row15917 : Covered 15917 15918 :=
  one (certified_pair (j:=15917) (d:=195) p4054378079 p4054378469 (by decide +kernel))
private theorem p667801 : Nat.Prime 667801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4054887673 : Nat.Prime 4054887673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (23, 1), (667801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p667801 .nil))))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4054887691 : Nat.Prime 4054887691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (59, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p6679 .nil)))))) (by decide +kernel)
private theorem row15918 : Covered 15918 15919 :=
  one (certified_pair (j:=15918) (d:=9) p4054887673 p4054887691 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p4055397083 : Nat.Prime 4055397083 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (311, 1), (397, 1), (1493, 1)]) (.cons p2 (.cons p11 (.cons p311 (.cons p397 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p144629 : Nat.Prime 144629 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p173 .nil)))) (by decide +kernel)
private theorem p4055397161 : Nat.Prime 4055397161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (701, 1), (144629, 1)]) (.cons p2 (.cons p5 (.cons p701 (.cons p144629 .nil)))) (by decide +kernel)
private theorem row15919 : Covered 15919 15920 :=
  one (certified_pair (j:=15919) (d:=39) p4055397083 p4055397161 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p13367 : Nat.Prime 13367 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p41 (.cons p163 .nil))) (by decide +kernel)
private theorem p106937 : Nat.Prime 106937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13367, 1)]) (.cons p2 (.cons p13367 .nil)) (by decide +kernel)
private theorem p4055906537 : Nat.Prime 4055906537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (431, 1), (106937, 1)]) (.cons p2 (.cons p11 (.cons p431 (.cons p106937 .nil)))) (by decide +kernel)
private theorem p18773 : Nat.Prime 18773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 2)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p4055906651 : Nat.Prime 4055906651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (29, 1), (149, 1), (18773, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p149 (.cons p18773 .nil))))) (by decide +kernel)
private theorem row15920 : Covered 15920 15921 :=
  one (certified_pair (j:=15920) (d:=57) p4055906537 p4055906651 (by decide +kernel))
private theorem p15823 : Nat.Prime 15823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p42727 : Nat.Prime 42727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7121, 1)]) (.cons p2 (.cons p3 (.cons p7121 .nil))) (by decide +kernel)
private theorem p4056415927 : Nat.Prime 4056415927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (15823, 1), (42727, 1)]) (.cons p2 (.cons p3 (.cons p15823 (.cons p42727 .nil)))) (by decide +kernel)
private theorem p24251 : Nat.Prime 24251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p4056416269 : Nat.Prime 4056416269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (263, 1), (24251, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p263 (.cons p24251 .nil))))) (by decide +kernel)
private theorem row15921 : Covered 15921 15922 :=
  one (certified_pair (j:=15921) (d:=171) p4056415927 p4056416269 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4056925517 : Nat.Prime 4056925517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (71, 1), (347, 1), (5881, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p347 (.cons p5881 .nil))))) (by decide +kernel)
private theorem p24851 : Nat.Prime 24851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4056925751 : Nat.Prime 4056925751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (653, 1), (24851, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p24851 .nil)))) (by decide +kernel)
private theorem row15922 : Covered 15922 15923 :=
  one (certified_pair (j:=15922) (d:=117) p4056925517 p4056925751 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p524081 : Nat.Prime 524081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (6551, 1)]) (.cons p2 (.cons p5 (.cons p6551 .nil))) (by decide +kernel)
private theorem p4057435103 : Nat.Prime 4057435103 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (79, 1), (524081, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p524081 .nil)))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p41959 : Nat.Prime 41959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4057435301 : Nat.Prime 4057435301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (967, 1), (41959, 1)]) (.cons p2 (.cons p5 (.cons p967 (.cons p41959 .nil)))) (by decide +kernel)
private theorem row15923 : Covered 15923 15924 :=
  one (certified_pair (j:=15923) (d:=99) p4057435103 p4057435301 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p30103 : Nat.Prime 30103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p173 .nil)))) (by decide +kernel)
private theorem p4057944607 : Nat.Prime 4057944607 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7489, 1), (30103, 1)]) (.cons p2 (.cons p3 (.cons p7489 (.cons p30103 .nil)))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p4057944997 : Nat.Prime 4057944997 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (1399, 1), (4933, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1399 (.cons p4933 .nil))))) (by decide +kernel)
private theorem row15924 : Covered 15924 15925 :=
  one (certified_pair (j:=15924) (d:=195) p4057944607 p4057944997 (by decide +kernel))
private theorem p49277 : Nat.Prime 49277 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (127, 1)]) (.cons p2 (.cons p97 (.cons p127 .nil))) (by decide +kernel)
private theorem p5716133 : Nat.Prime 5716133 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (49277, 1)]) (.cons p2 (.cons p29 (.cons p49277 .nil))) (by decide +kernel)
private theorem p4058454431 : Nat.Prime 4058454431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (71, 1), (5716133, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p5716133 .nil)))) (by decide +kernel)
private theorem p4058454437 : Nat.Prime 4058454437 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 2), (601, 2)]) (.cons p2 (.cons p53 (.cons p601 .nil))) (by decide +kernel)
private theorem row15925 : Covered 15925 15926 :=
  one (certified_pair (j:=15925) (d:=3) p4058454431 p4058454437 (by decide +kernel))
private theorem p8171 : Nat.Prime 8171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1291019 : Nat.Prime 1291019 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (8171, 1)]) (.cons p2 (.cons p79 (.cons p8171 .nil))) (by decide +kernel)
private theorem p15492229 : Nat.Prime 15492229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1291019, 1)]) (.cons p2 (.cons p3 (.cons p1291019 .nil))) (by decide +kernel)
private theorem p4058963999 : Nat.Prime 4058963999 :=
  certified_prime (a:=17) (f:=[(2, 1), (131, 1), (15492229, 1)]) (.cons p2 (.cons p131 (.cons p15492229 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p163063 : Nat.Prime 163063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (9059, 1)]) (.cons p2 (.cons p3 (.cons p9059 .nil))) (by decide +kernel)
private theorem p4058964197 : Nat.Prime 4058964197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (127, 1), (163063, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p163063 .nil)))) (by decide +kernel)
private theorem row15926 : Covered 15926 15927 :=
  one (certified_pair (j:=15926) (d:=99) p4058963999 p4058964197 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p4059472969 : Nat.Prime 4059472969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (19, 1), (919, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p919 (.cons p3229 .nil))))) (by decide +kernel)
private theorem p9227 : Nat.Prime 9227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p659 .nil))) (by decide +kernel)
private theorem p6698803 : Nat.Prime 6698803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (9227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9227 .nil)))) (by decide +kernel)
private theorem p4059474619 : Nat.Prime 4059474619 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (101, 1), (6698803, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p6698803 .nil)))) (by decide +kernel)
private theorem row15927 : Covered 15927 15928 :=
  one (certified_pair (j:=15927) (d:=825) p4059472969 p4059474619 (by decide +kernel))
private theorem p48751 : Nat.Prime 48751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p101499583 : Nat.Prime 101499583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (347, 1), (48751, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p48751 .nil)))) (by decide +kernel)
private theorem p4059983321 : Nat.Prime 4059983321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (101499583, 1)]) (.cons p2 (.cons p5 (.cons p101499583 .nil))) (by decide +kernel)
private theorem p37489 : Nat.Prime 37489 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4059983723 : Nat.Prime 4059983723 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (313, 1), (37489, 1)]) (.cons p2 (.cons p173 (.cons p313 (.cons p37489 .nil)))) (by decide +kernel)
private theorem row15928 : Covered 15928 15929 :=
  one (certified_pair (j:=15928) (d:=201) p4059983321 p4059983723 (by decide +kernel))
private theorem p46141969 : Nat.Prime 46141969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (47, 1), (113, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p113 (.cons p181 .nil))))) (by decide +kernel)
private theorem p4060493273 : Nat.Prime 4060493273 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (46141969, 1)]) (.cons p2 (.cons p11 (.cons p46141969 .nil))) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p71437 : Nat.Prime 71437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5953, 1)]) (.cons p2 (.cons p3 (.cons p5953 .nil))) (by decide +kernel)
private theorem p285749 : Nat.Prime 285749 :=
  certified_prime (a:=2) (f:=[(2, 2), (71437, 1)]) (.cons p2 (.cons p71437 .nil)) (by decide +kernel)
private theorem p4060493291 : Nat.Prime 4060493291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (29, 1), (285749, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p285749 .nil))))) (by decide +kernel)
private theorem row15929 : Covered 15929 15930 :=
  one (certified_pair (j:=15929) (d:=9) p4060493273 p4060493291 (by decide +kernel))
private theorem p135366769 : Nat.Prime 135366769 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (47, 1), (59, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 (.cons p113 .nil))))) (by decide +kernel)
private theorem p4061003071 : Nat.Prime 4061003071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (135366769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p135366769 .nil)))) (by decide +kernel)
private theorem p4061003077 : Nat.Prime 4061003077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (19, 2), (43, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem row15930 : Covered 15930 15931 :=
  one (certified_pair (j:=15930) (d:=3) p4061003071 p4061003077 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p53440957 : Nat.Prime 53440957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (109, 1), (13619, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p13619 .nil)))) (by decide +kernel)
private theorem p4061512733 : Nat.Prime 4061512733 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (53440957, 1)]) (.cons p2 (.cons p19 (.cons p53440957 .nil))) (by decide +kernel)
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p98849 : Nat.Prime 98849 :=
  certified_prime (a:=3) (f:=[(2, 5), (3089, 1)]) (.cons p2 (.cons p3089 .nil)) (by decide +kernel)
private theorem p790793 : Nat.Prime 790793 :=
  certified_prime (a:=3) (f:=[(2, 3), (98849, 1)]) (.cons p2 (.cons p98849 .nil)) (by decide +kernel)
private theorem p18979033 : Nat.Prime 18979033 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (790793, 1)]) (.cons p2 (.cons p3 (.cons p790793 .nil))) (by decide +kernel)
private theorem p4061513063 : Nat.Prime 4061513063 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (18979033, 1)]) (.cons p2 (.cons p107 (.cons p18979033 .nil))) (by decide +kernel)
private theorem row15931 : Covered 15931 15932 :=
  one (certified_pair (j:=15931) (d:=165) p4061512733 p4061513063 (by decide +kernel))
private theorem p77213 : Nat.Prime 77213 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (199, 1)]) (.cons p2 (.cons p97 (.cons p199 .nil))) (by decide +kernel)
private theorem p14824897 : Nat.Prime 14824897 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (77213, 1)]) (.cons p2 (.cons p3 (.cons p77213 .nil))) (by decide +kernel)
private theorem p4062021779 : Nat.Prime 4062021779 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (14824897, 1)]) (.cons p2 (.cons p137 (.cons p14824897 .nil))) (by decide +kernel)
private theorem p3022339 : Nat.Prime 3022339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p181 .nil))))) (by decide +kernel)
private theorem p36268069 : Nat.Prime 36268069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3022339, 1)]) (.cons p2 (.cons p3 (.cons p3022339 .nil))) (by decide +kernel)
private theorem p4062023729 : Nat.Prime 4062023729 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (36268069, 1)]) (.cons p2 (.cons p7 (.cons p36268069 .nil))) (by decide +kernel)
private theorem row15932 : Covered 15932 15933 :=
  one (certified_pair (j:=15932) (d:=975) p4062021779 p4062023729 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p4062532267 : Nat.Prime 4062532267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (859, 1), (6737, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p859 (.cons p6737 .nil))))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p4062533017 : Nat.Prime 4062533017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (1451, 1), (2713, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1451 (.cons p2713 .nil))))) (by decide +kernel)
private theorem row15933 : Covered 15933 15934 :=
  one (certified_pair (j:=15933) (d:=375) p4062532267 p4062533017 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p46663 : Nat.Prime 46663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p101 .nil))))) (by decide +kernel)
private theorem p253940047 : Nat.Prime 253940047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (907, 1), (46663, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p46663 .nil)))) (by decide +kernel)
private theorem p4063040753 : Nat.Prime 4063040753 :=
  certified_prime (a:=3) (f:=[(2, 4), (253940047, 1)]) (.cons p2 (.cons p253940047 .nil)) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p4063044371 : Nat.Prime 4063044371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (17, 1), (37, 1), (8389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p37 (.cons p8389 .nil))))))) (by decide +kernel)
private theorem row15934 : Covered 15934 15935 :=
  one (certified_pair (j:=15934) (d:=1809) p4063040753 p4063044371 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p48733 : Nat.Prime 48733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p131 .nil)))) (by decide +kernel)
private theorem p290253749 : Nat.Prime 290253749 :=
  certified_prime (a:=2) (f:=[(2, 2), (1489, 1), (48733, 1)]) (.cons p2 (.cons p1489 (.cons p48733 .nil))) (by decide +kernel)
private theorem p4063552487 : Nat.Prime 4063552487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (290253749, 1)]) (.cons p2 (.cons p7 (.cons p290253749 .nil))) (by decide +kernel)
private theorem p22369 : Nat.Prime 22369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p4063552541 : Nat.Prime 4063552541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (31, 1), (293, 1), (22369, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p293 (.cons p22369 .nil))))) (by decide +kernel)
private theorem row15935 : Covered 15935 15936 :=
  one (certified_pair (j:=15935) (d:=27) p4063552487 p4063552541 (by decide +kernel))
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4064062267 : Nat.Prime 4064062267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (227, 1), (4759, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p227 (.cons p4759 .nil)))))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p194863 : Nat.Prime 194863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p691 .nil)))) (by decide +kernel)
private theorem p4064062729 : Nat.Prime 4064062729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (79, 1), (194863, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p194863 .nil))))) (by decide +kernel)
private theorem row15936 : Covered 15936 15937 :=
  one (certified_pair (j:=15936) (d:=231) p4064062267 p4064062729 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p4064572319 : Nat.Prime 4064572319 :=
  certified_prime (a:=11) (f:=[(2, 1), (587, 1), (821, 1), (4217, 1)]) (.cons p2 (.cons p587 (.cons p821 (.cons p4217 .nil)))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p25303 : Nat.Prime 25303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4217, 1)]) (.cons p2 (.cons p3 (.cons p4217 .nil))) (by decide +kernel)
private theorem p4064572709 : Nat.Prime 4064572709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (5737, 1), (25303, 1)]) (.cons p2 (.cons p7 (.cons p5737 (.cons p25303 .nil)))) (by decide +kernel)
private theorem row15937 : Covered 15937 15938 :=
  one (certified_pair (j:=15937) (d:=195) p4064572319 p4064572709 (by decide +kernel))
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4065081971 : Nat.Prime 4065081971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 2), (109, 1), (2017, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p109 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p26699 : Nat.Prime 26699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1907, 1)]) (.cons p2 (.cons p7 (.cons p1907 .nil))) (by decide +kernel)
private theorem p19543669 : Nat.Prime 19543669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (26699, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p26699 .nil)))) (by decide +kernel)
private theorem p4065083153 : Nat.Prime 4065083153 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (19543669, 1)]) (.cons p2 (.cons p13 (.cons p19543669 .nil))) (by decide +kernel)
private theorem row15938 : Covered 15938 15939 :=
  one (certified_pair (j:=15938) (d:=591) p4065081971 p4065083153 (by decide +kernel))
private theorem p684443 : Nat.Prime 684443 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (53, 1), (587, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p587 .nil)))) (by decide +kernel)
private theorem p4106659 : Nat.Prime 4106659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (684443, 1)]) (.cons p2 (.cons p3 (.cons p684443 .nil))) (by decide +kernel)
private theorem p4065592411 : Nat.Prime 4065592411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (4106659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4106659 .nil))))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p4065592873 : Nat.Prime 4065592873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (47, 1), (157, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p157 (.cons p2087 .nil)))))) (by decide +kernel)
private theorem row15939 : Covered 15939 15940 :=
  one (certified_pair (j:=15939) (d:=231) p4065592411 p4065592873 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p4066102751 : Nat.Prime 4066102751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (2687, 1), (6053, 1)]) (.cons p2 (.cons p5 (.cons p2687 (.cons p6053 .nil)))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p31883 : Nat.Prime 31883 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (839, 1)]) (.cons p2 (.cons p19 (.cons p839 .nil))) (by decide +kernel)
private theorem p4066102757 : Nat.Prime 4066102757 :=
  certified_prime (a:=2) (f:=[(2, 2), (31883, 2)]) (.cons p2 (.cons p31883 .nil)) (by decide +kernel)
private theorem row15940 : Covered 15940 15941 :=
  one (certified_pair (j:=15940) (d:=3) p4066102751 p4066102757 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1016653219 : Nat.Prime 1016653219 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (307, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p307 (.cons p2131 .nil)))))) (by decide +kernel)
private theorem p4066612877 : Nat.Prime 4066612877 :=
  certified_prime (a:=2) (f:=[(2, 2), (1016653219, 1)]) (.cons p2 (.cons p1016653219 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p25189 : Nat.Prime 25189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p2099 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p40361 : Nat.Prime 40361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p2033306459 : Nat.Prime 2033306459 :=
  certified_prime (a:=2) (f:=[(2, 1), (25189, 1), (40361, 1)]) (.cons p2 (.cons p25189 (.cons p40361 .nil))) (by decide +kernel)
private theorem p4066612919 : Nat.Prime 4066612919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2033306459, 1)]) (.cons p2 (.cons p2033306459 .nil)) (by decide +kernel)
private theorem row15941 : Covered 15941 15942 :=
  one (certified_pair (j:=15941) (d:=21) p4066612877 p4066612919 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p4067122999 : Nat.Prime 4067122999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1), (653, 1), (3947, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p653 (.cons p3947 .nil))))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4067123149 : Nat.Prime 4067123149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (827, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p827 (.cons p1129 .nil))))) (by decide +kernel)
private theorem row15942 : Covered 15942 15943 :=
  one (certified_pair (j:=15942) (d:=75) p4067122999 p4067123149 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21787 : Nat.Prime 21787 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p4067632901 : Nat.Prime 4067632901 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 2), (1867, 1), (21787, 1)]) (.cons p2 (.cons p5 (.cons p1867 (.cons p21787 .nil)))) (by decide +kernel)
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p337339 : Nat.Prime 337339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (6247, 1)]) (.cons p2 (.cons p3 (.cons p6247 .nil))) (by decide +kernel)
private theorem p4067633663 : Nat.Prime 4067633663 :=
  certified_prime (a:=5) (f:=[(2, 1), (6029, 1), (337339, 1)]) (.cons p2 (.cons p6029 (.cons p337339 .nil))) (by decide +kernel)
private theorem row15943 : Covered 15943 15944 :=
  one (certified_pair (j:=15943) (d:=381) p4067632901 p4067633663 (by decide +kernel))
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p4068143501 : Nat.Prime 4068143501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (2713, 1), (2999, 1)]) (.cons p2 (.cons p5 (.cons p2713 (.cons p2999 .nil)))) (by decide +kernel)
private theorem p1202881 : Nat.Prime 1202881 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 .nil))))) (by decide +kernel)
private theorem p4068143543 : Nat.Prime 4068143543 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (89, 1), (1202881, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p1202881 .nil)))) (by decide +kernel)
private theorem row15944 : Covered 15944 15945 :=
  one (certified_pair (j:=15944) (d:=21) p4068143501 p4068143543 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p155387 : Nat.Prime 155387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1009, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p4068653209 : Nat.Prime 4068653209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1091, 1), (155387, 1)]) (.cons p2 (.cons p3 (.cons p1091 (.cons p155387 .nil)))) (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p678109063 : Nat.Prime 678109063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (157, 1), (11801, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p157 (.cons p11801 .nil))))) (by decide +kernel)
private theorem p4068654379 : Nat.Prime 4068654379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (678109063, 1)]) (.cons p2 (.cons p3 (.cons p678109063 .nil))) (by decide +kernel)
private theorem row15945 : Covered 15945 15946 :=
  one (certified_pair (j:=15945) (d:=585) p4068653209 p4068654379 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p28619 : Nat.Prime 28619 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (349, 1)]) (.cons p2 (.cons p41 (.cons p349 .nil))) (by decide +kernel)
private theorem p4069163897 : Nat.Prime 4069163897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2539, 1), (28619, 1)]) (.cons p2 (.cons p7 (.cons p2539 (.cons p28619 .nil)))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1529761 : Nat.Prime 1529761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (3187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3187 .nil)))) (by decide +kernel)
private theorem p107083271 : Nat.Prime 107083271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1529761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1529761 .nil)))) (by decide +kernel)
private theorem p4069164299 : Nat.Prime 4069164299 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (107083271, 1)]) (.cons p2 (.cons p19 (.cons p107083271 .nil))) (by decide +kernel)
private theorem row15946 : Covered 15946 15947 :=
  one (certified_pair (j:=15946) (d:=201) p4069163897 p4069164299 (by decide +kernel))
private theorem p46246297 : Nat.Prime 46246297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (61, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p61 (.cons p1019 .nil))))) (by decide +kernel)
private theorem p4069674137 : Nat.Prime 4069674137 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (46246297, 1)]) (.cons p2 (.cons p11 (.cons p46246297 .nil))) (by decide +kernel)
private theorem p15107 : Nat.Prime 15107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p4069674731 : Nat.Prime 4069674731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (79, 1), (15107, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p79 (.cons p15107 .nil)))))) (by decide +kernel)
private theorem row15947 : Covered 15947 15948 :=
  one (certified_pair (j:=15947) (d:=297) p4069674137 p4069674731 (by decide +kernel))
private theorem p13183 : Nat.Prime 13183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 3)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p52733 : Nat.Prime 52733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13183, 1)]) (.cons p2 (.cons p13183 .nil)) (by decide +kernel)
private theorem p105467 : Nat.Prime 105467 :=
  certified_prime (a:=2) (f:=[(2, 1), (52733, 1)]) (.cons p2 (.cons p52733 .nil)) (by decide +kernel)
private theorem p2531209 : Nat.Prime 2531209 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (105467, 1)]) (.cons p2 (.cons p3 (.cons p105467 .nil))) (by decide +kernel)
private theorem p4070184073 : Nat.Prime 4070184073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (67, 1), (2531209, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p2531209 .nil)))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p46639 : Nat.Prime 46639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (2591, 1)]) (.cons p2 (.cons p3 (.cons p2591 .nil))) (by decide +kernel)
private theorem p4070185531 : Nat.Prime 4070185531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2909, 1), (46639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2909 (.cons p46639 .nil))))) (by decide +kernel)
private theorem row15948 : Covered 15948 15949 :=
  one (certified_pair (j:=15948) (d:=729) p4070184073 p4070185531 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p26633 : Nat.Prime 26633 :=
  certified_prime (a:=3) (f:=[(2, 3), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p43305259 : Nat.Prime 43305259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1), (26633, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p26633 .nil)))) (by decide +kernel)
private theorem p4070694347 : Nat.Prime 4070694347 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (43305259, 1)]) (.cons p2 (.cons p47 (.cons p43305259 .nil))) (by decide +kernel)
private theorem p75641 : Nat.Prime 75641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4070696057 : Nat.Prime 4070696057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 2), (75641, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p75641 .nil)))) (by decide +kernel)
private theorem row15949 : Covered 15949 15950 :=
  one (certified_pair (j:=15949) (d:=855) p4070694347 p4070696057 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p407120563 : Nat.Prime 407120563 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (23, 1), (73, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p73 (.cons p709 .nil)))))) (by decide +kernel)
private theorem p4071205631 : Nat.Prime 4071205631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (407120563, 1)]) (.cons p2 (.cons p5 (.cons p407120563 .nil))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p4071205637 : Nat.Prime 4071205637 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 2), (523, 2)]) (.cons p2 (.cons p61 (.cons p523 .nil))) (by decide +kernel)
private theorem row15950 : Covered 15950 15951 :=
  one (certified_pair (j:=15950) (d:=3) p4071205631 p4071205637 (by decide +kernel))
private theorem p4071715957 : Nat.Prime 4071715957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 3), (11, 1), (31, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 (.cons p967 .nil)))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p634817 : Nat.Prime 634817 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4071716239 : Nat.Prime 4071716239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1069, 1), (634817, 1)]) (.cons p2 (.cons p3 (.cons p1069 (.cons p634817 .nil)))) (by decide +kernel)
private theorem row15951 : Covered 15951 15952 :=
  one (certified_pair (j:=15951) (d:=141) p4071715957 p4071716239 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p509028287 : Nat.Prime 509028287 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (61, 1), (139, 1), (2309, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p139 (.cons p2309 .nil))))) (by decide +kernel)
private theorem p4072226297 : Nat.Prime 4072226297 :=
  certified_prime (a:=3) (f:=[(2, 3), (509028287, 1)]) (.cons p2 (.cons p509028287 .nil)) (by decide +kernel)
private theorem p36943 : Nat.Prime 36943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4072226891 : Nat.Prime 4072226891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (151, 1), (36943, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p151 (.cons p36943 .nil))))) (by decide +kernel)
private theorem row15952 : Covered 15952 15953 :=
  one (certified_pair (j:=15952) (d:=297) p4072226297 p4072226891 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4072736747 : Nat.Prime 4072736747 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (1217, 1), (9901, 1)]) (.cons p2 (.cons p13 (.cons p1217 (.cons p9901 .nil)))) (by decide +kernel)
private theorem p31181 : Nat.Prime 31181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p1559 .nil))) (by decide +kernel)
private theorem p4072737497 : Nat.Prime 4072737497 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (563, 1), (31181, 1)]) (.cons p2 (.cons p29 (.cons p563 (.cons p31181 .nil)))) (by decide +kernel)
private theorem row15953 : Covered 15953 15954 :=
  one (certified_pair (j:=15953) (d:=375) p4072736747 p4072737497 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p23627 : Nat.Prime 23627 :=
  certified_prime (a:=2) (f:=[(2, 1), (11813, 1)]) (.cons p2 (.cons p11813 .nil)) (by decide +kernel)
private theorem p4073247547 : Nat.Prime 4073247547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (487, 1), (23627, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p487 (.cons p23627 .nil))))) (by decide +kernel)
private theorem p812051 : Nat.Prime 812051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (109, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p149 .nil)))) (by decide +kernel)
private theorem p4073247817 : Nat.Prime 4073247817 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (812051, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p812051 .nil))))) (by decide +kernel)
private theorem row15954 : Covered 15954 15955 :=
  one (certified_pair (j:=15954) (d:=135) p4073247547 p4073247817 (by decide +kernel))
private theorem p70237201 : Nat.Prime 70237201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (17, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p4073757659 : Nat.Prime 4073757659 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (70237201, 1)]) (.cons p2 (.cons p29 (.cons p70237201 .nil))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p12487 : Nat.Prime 12487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p2081 .nil))) (by decide +kernel)
private theorem p509219861 : Nat.Prime 509219861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2039, 1), (12487, 1)]) (.cons p2 (.cons p5 (.cons p2039 (.cons p12487 .nil)))) (by decide +kernel)
private theorem p4073758889 : Nat.Prime 4073758889 :=
  certified_prime (a:=3) (f:=[(2, 3), (509219861, 1)]) (.cons p2 (.cons p509219861 .nil)) (by decide +kernel)
private theorem row15955 : Covered 15955 15956 :=
  one (certified_pair (j:=15955) (d:=615) p4073757659 p4073758889 (by decide +kernel))
private theorem p180533 : Nat.Prime 180533 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (373, 1)]) (.cons p2 (.cons p11 (.cons p373 .nil))) (by decide +kernel)
private theorem p78351323 : Nat.Prime 78351323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (180533, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p180533 .nil)))) (by decide +kernel)
private theorem p156702647 : Nat.Prime 156702647 :=
  certified_prime (a:=5) (f:=[(2, 1), (78351323, 1)]) (.cons p2 (.cons p78351323 .nil)) (by decide +kernel)
private theorem p4074268823 : Nat.Prime 4074268823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (156702647, 1)]) (.cons p2 (.cons p13 (.cons p156702647 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p734897 : Nat.Prime 734897 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (1997, 1)]) (.cons p2 (.cons p23 (.cons p1997 .nil))) (by decide +kernel)
private theorem p1018567243 : Nat.Prime 1018567243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (734897, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p734897 .nil))))) (by decide +kernel)
private theorem p4074268973 : Nat.Prime 4074268973 :=
  certified_prime (a:=2) (f:=[(2, 2), (1018567243, 1)]) (.cons p2 (.cons p1018567243 .nil)) (by decide +kernel)
private theorem row15956 : Covered 15956 15957 :=
  one (certified_pair (j:=15956) (d:=75) p4074268823 p4074268973 (by decide +kernel))
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p53479 : Nat.Prime 53479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p4074778927 : Nat.Prime 4074778927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (83, 1), (53479, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p53479 .nil))))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p67913003 : Nat.Prime 67913003 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (647, 1), (1693, 1)]) (.cons p2 (.cons p31 (.cons p647 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p4074780181 : Nat.Prime 4074780181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (67913003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67913003 .nil)))) (by decide +kernel)
private theorem row15957 : Covered 15957 15958 :=
  one (certified_pair (j:=15957) (d:=627) p4074778927 p4074780181 (by decide +kernel))
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1018822429 : Nat.Prime 1018822429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13, 1), (97, 1), (7481, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p7481 .nil))))) (by decide +kernel)
private theorem p4075289717 : Nat.Prime 4075289717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1018822429, 1)]) (.cons p2 (.cons p1018822429 .nil)) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p305219 : Nat.Prime 305219 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (191, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p191 .nil)))) (by decide +kernel)
private theorem p610439 : Nat.Prime 610439 :=
  certified_prime (a:=7) (f:=[(2, 1), (305219, 1)]) (.cons p2 (.cons p305219 .nil)) (by decide +kernel)
private theorem p2037645383 : Nat.Prime 2037645383 :=
  certified_prime (a:=5) (f:=[(2, 1), (1669, 1), (610439, 1)]) (.cons p2 (.cons p1669 (.cons p610439 .nil))) (by decide +kernel)
private theorem p4075290767 : Nat.Prime 4075290767 :=
  certified_prime (a:=5) (f:=[(2, 1), (2037645383, 1)]) (.cons p2 (.cons p2037645383 .nil)) (by decide +kernel)
private theorem row15958 : Covered 15958 15959 :=
  one (certified_pair (j:=15958) (d:=525) p4075289717 p4075290767 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1106953 : Nat.Prime 1106953 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p599 .nil))))) (by decide +kernel)
private theorem p4075800947 : Nat.Prime 4075800947 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (263, 1), (1106953, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p1106953 .nil)))) (by decide +kernel)
private theorem p72307 : Nat.Prime 72307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4075800977 : Nat.Prime 4075800977 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (271, 1), (72307, 1)]) (.cons p2 (.cons p13 (.cons p271 (.cons p72307 .nil)))) (by decide +kernel)
private theorem row15959 : Covered 15959 15960 :=
  one (certified_pair (j:=15959) (d:=15) p4075800947 p4075800977 (by decide +kernel))
private theorem p510049 : Nat.Prime 510049 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p4076311609 : Nat.Prime 4076311609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (37, 1), (510049, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p510049 .nil)))) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p77813 : Nat.Prime 77813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p4076311819 : Nat.Prime 4076311819 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (8731, 1), (77813, 1)]) (.cons p2 (.cons p3 (.cons p8731 (.cons p77813 .nil)))) (by decide +kernel)
private theorem row15960 : Covered 15960 15961 :=
  one (certified_pair (j:=15960) (d:=105) p4076311609 p4076311819 (by decide +kernel))
private theorem p32803 : Nat.Prime 32803 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p71 .nil))))) (by decide +kernel)
private theorem p62141 : Nat.Prime 62141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p239 .nil)))) (by decide +kernel)
private theorem p4076822447 : Nat.Prime 4076822447 :=
  certified_prime (a:=5) (f:=[(2, 1), (32803, 1), (62141, 1)]) (.cons p2 (.cons p32803 (.cons p62141 .nil))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p201743 : Nat.Prime 201743 :=
  certified_prime (a:=10) (f:=[(2, 1), (19, 1), (5309, 1)]) (.cons p2 (.cons p19 (.cons p5309 .nil))) (by decide +kernel)
private theorem p1019205637 : Nat.Prime 1019205637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (421, 1), (201743, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p201743 .nil)))) (by decide +kernel)
private theorem p4076822549 : Nat.Prime 4076822549 :=
  certified_prime (a:=2) (f:=[(2, 2), (1019205637, 1)]) (.cons p2 (.cons p1019205637 .nil)) (by decide +kernel)
private theorem row15961 : Covered 15961 15962 :=
  one (certified_pair (j:=15961) (d:=51) p4076822447 p4076822549 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p4077333107 : Nat.Prime 4077333107 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (67, 1), (151, 1), (2617, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 (.cons p151 (.cons p2617 .nil)))))) (by decide +kernel)
private theorem p3920513 : Nat.Prime 3920513 :=
  certified_prime (a:=3) (f:=[(2, 7), (109, 1), (281, 1)]) (.cons p2 (.cons p109 (.cons p281 .nil))) (by decide +kernel)
private theorem p4077333521 : Nat.Prime 4077333521 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (13, 1), (3920513, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3920513 .nil)))) (by decide +kernel)
private theorem row15962 : Covered 15962 15963 :=
  one (certified_pair (j:=15962) (d:=207) p4077333107 p4077333521 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p169910173 : Nat.Prime 169910173 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (17, 1), (313, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p313 (.cons p887 .nil))))) (by decide +kernel)
private theorem p4077844153 : Nat.Prime 4077844153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (169910173, 1)]) (.cons p2 (.cons p3 (.cons p169910173 .nil))) (by decide +kernel)
private theorem p36151 : Nat.Prime 36151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p361511 : Nat.Prime 361511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (36151, 1)]) (.cons p2 (.cons p5 (.cons p36151 .nil))) (by decide +kernel)
private theorem p67964069 : Nat.Prime 67964069 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (361511, 1)]) (.cons p2 (.cons p47 (.cons p361511 .nil))) (by decide +kernel)
private theorem p135928139 : Nat.Prime 135928139 :=
  certified_prime (a:=2) (f:=[(2, 1), (67964069, 1)]) (.cons p2 (.cons p67964069 .nil)) (by decide +kernel)
private theorem p4077844171 : Nat.Prime 4077844171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (135928139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p135928139 .nil)))) (by decide +kernel)
private theorem row15963 : Covered 15963 15964 :=
  one (certified_pair (j:=15963) (d:=9) p4077844153 p4077844171 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p40853 : Nat.Prime 40853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1459, 1)]) (.cons p2 (.cons p7 (.cons p1459 .nil))) (by decide +kernel)
private theorem p4078354991 : Nat.Prime 4078354991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (67, 1), (149, 1), (40853, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p149 (.cons p40853 .nil))))) (by decide +kernel)
private theorem p97039 : Nat.Prime 97039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (599, 1)]) (.cons p2 (.cons p3 (.cons p599 .nil))) (by decide +kernel)
private theorem p4078355093 : Nat.Prime 4078355093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (79, 1), (97039, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p79 (.cons p97039 .nil))))) (by decide +kernel)
private theorem row15964 : Covered 15964 15965 :=
  one (certified_pair (j:=15964) (d:=51) p4078354991 p4078355093 (by decide +kernel))
private theorem p1194047 : Nat.Prime 1194047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (29, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p173 .nil))))) (by decide +kernel)
private theorem p16716659 : Nat.Prime 16716659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1194047, 1)]) (.cons p2 (.cons p7 (.cons p1194047 .nil))) (by decide +kernel)
private theorem p2039432399 : Nat.Prime 2039432399 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (16716659, 1)]) (.cons p2 (.cons p61 (.cons p16716659 .nil))) (by decide +kernel)
private theorem p4078864799 : Nat.Prime 4078864799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2039432399, 1)]) (.cons p2 (.cons p2039432399 .nil)) (by decide +kernel)
private theorem p1019716777 : Nat.Prime 1019716777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (13, 1), (19, 1), (23, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p23 (.cons p277 .nil)))))) (by decide +kernel)
private theorem p4078867109 : Nat.Prime 4078867109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1019716777, 1)]) (.cons p2 (.cons p1019716777 .nil)) (by decide +kernel)
private theorem row15965 : Covered 15965 15966 :=
  one (certified_pair (j:=15965) (d:=1155) p4078864799 p4078867109 (by decide +kernel))
private theorem p4079376463 : Nat.Prime 4079376463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (83, 2), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p83 (.cons p613 .nil)))))) (by decide +kernel)
private theorem p113316037 : Nat.Prime 113316037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (419, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p419 (.cons p727 .nil))))) (by decide +kernel)
private theorem p4079377333 : Nat.Prime 4079377333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (113316037, 1)]) (.cons p2 (.cons p3 (.cons p113316037 .nil))) (by decide +kernel)
private theorem row15966 : Covered 15966 15967 :=
  one (certified_pair (j:=15966) (d:=435) p4079376463 p4079377333 (by decide +kernel))
private theorem p610031 : Nat.Prime 610031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p107365457 : Nat.Prime 107365457 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (610031, 1)]) (.cons p2 (.cons p11 (.cons p610031 .nil))) (by decide +kernel)
private theorem p4079887367 : Nat.Prime 4079887367 :=
  certified_prime (a:=10) (f:=[(2, 1), (19, 1), (107365457, 1)]) (.cons p2 (.cons p19 (.cons p107365457 .nil))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p23197 : Nat.Prime 23197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p1933 .nil))) (by decide +kernel)
private theorem p203994419 : Nat.Prime 203994419 :=
  certified_prime (a:=2) (f:=[(2, 1), (4397, 1), (23197, 1)]) (.cons p2 (.cons p4397 (.cons p23197 .nil))) (by decide +kernel)
private theorem p4079888381 : Nat.Prime 4079888381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (203994419, 1)]) (.cons p2 (.cons p5 (.cons p203994419 .nil))) (by decide +kernel)
private theorem row15967 : Covered 15967 15968 :=
  one (certified_pair (j:=15967) (d:=507) p4079887367 p4079888381 (by decide +kernel))
private theorem p141917 : Nat.Prime 141917 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2087, 1)]) (.cons p2 (.cons p17 (.cons p2087 .nil))) (by decide +kernel)
private theorem p3406009 : Nat.Prime 3406009 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (141917, 1)]) (.cons p2 (.cons p3 (.cons p141917 .nil))) (by decide +kernel)
private theorem p4080398783 : Nat.Prime 4080398783 :=
  certified_prime (a:=5) (f:=[(2, 1), (599, 1), (3406009, 1)]) (.cons p2 (.cons p599 (.cons p3406009 .nil))) (by decide +kernel)
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4080398981 : Nat.Prime 4080398981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (53, 1), (79, 1), (6961, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p79 (.cons p6961 .nil)))))) (by decide +kernel)
private theorem row15968 : Covered 15968 15969 :=
  one (certified_pair (j:=15968) (d:=99) p4080398783 p4080398981 (by decide +kernel))
private theorem p4080909643 : Nat.Prime 4080909643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (109, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p109 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p11317 : Nat.Prime 11317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4080910201 : Nat.Prime 4080910201 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (601, 1), (11317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p601 (.cons p11317 .nil))))) (by decide +kernel)
private theorem row15969 : Covered 15969 15970 :=
  one (certified_pair (j:=15969) (d:=279) p4080909643 p4080910201 (by decide +kernel))
private theorem p134923 : Nat.Prime 134923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p199 .nil)))) (by decide +kernel)
private theorem p4081420751 : Nat.Prime 4081420751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (11, 2), (134923, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p134923 .nil)))) (by decide +kernel)
private theorem p25013 : Nat.Prime 25013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (37, 1)]) (.cons p2 (.cons p13 (.cons p37 .nil))) (by decide +kernel)
private theorem p4081421237 : Nat.Prime 4081421237 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (113, 1), (25013, 1)]) (.cons p2 (.cons p19 (.cons p113 (.cons p25013 .nil)))) (by decide +kernel)
private theorem row15970 : Covered 15970 15971 :=
  one (certified_pair (j:=15970) (d:=243) p4081420751 p4081421237 (by decide +kernel))
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p25919 : Nat.Prime 25919 :=
  certified_prime (a:=11) (f:=[(2, 1), (12959, 1)]) (.cons p2 (.cons p12959 .nil)) (by decide +kernel)
private theorem p120056809 : Nat.Prime 120056809 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (193, 1), (25919, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p25919 .nil)))) (by decide +kernel)
private theorem p4081931507 : Nat.Prime 4081931507 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (120056809, 1)]) (.cons p2 (.cons p17 (.cons p120056809 .nil))) (by decide +kernel)
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p4081932689 : Nat.Prime 4081932689 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (1489, 1), (5527, 1)]) (.cons p2 (.cons p31 (.cons p1489 (.cons p5527 .nil)))) (by decide +kernel)
private theorem row15971 : Covered 15971 15972 :=
  one (certified_pair (j:=15971) (d:=591) p4081931507 p4081932689 (by decide +kernel))
private theorem p86171 : Nat.Prime 86171 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1231, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p689369 : Nat.Prime 689369 :=
  certified_prime (a:=3) (f:=[(2, 3), (86171, 1)]) (.cons p2 (.cons p86171 .nil)) (by decide +kernel)
private theorem p4082443219 : Nat.Prime 4082443219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1), (689369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p689369 .nil))))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4082443249 : Nat.Prime 4082443249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (37, 1), (151, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p151 (.cons p1171 .nil)))))) (by decide +kernel)
private theorem row15972 : Covered 15972 15973 :=
  one (certified_pair (j:=15972) (d:=15) p4082443219 p4082443249 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p85061 : Nat.Prime 85061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4253, 1)]) (.cons p2 (.cons p5 (.cons p4253 .nil))) (by decide +kernel)
private theorem p170123 : Nat.Prime 170123 :=
  certified_prime (a:=2) (f:=[(2, 1), (85061, 1)]) (.cons p2 (.cons p85061 .nil)) (by decide +kernel)
private theorem p2041477 : Nat.Prime 2041477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (170123, 1)]) (.cons p2 (.cons p3 (.cons p170123 .nil))) (by decide +kernel)
private theorem p2041477001 : Nat.Prime 2041477001 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 3), (2041477, 1)]) (.cons p2 (.cons p5 (.cons p2041477 .nil))) (by decide +kernel)
private theorem p4082954003 : Nat.Prime 4082954003 :=
  certified_prime (a:=2) (f:=[(2, 1), (2041477001, 1)]) (.cons p2 (.cons p2041477001 .nil)) (by decide +kernel)
private theorem p10207387 : Nat.Prime 10207387 :=
  certified_prime (a:=34) (f:=[(2, 1), (3, 2), (7, 2), (71, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p163 .nil))))) (by decide +kernel)
private theorem p4082954801 : Nat.Prime 4082954801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (10207387, 1)]) (.cons p2 (.cons p5 (.cons p10207387 .nil))) (by decide +kernel)
private theorem row15973 : Covered 15973 15974 :=
  one (certified_pair (j:=15973) (d:=399) p4082954003 p4082954801 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p51971 : Nat.Prime 51971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5197, 1)]) (.cons p2 (.cons p5 (.cons p5197 .nil))) (by decide +kernel)
private theorem p4083465413 : Nat.Prime 4083465413 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1511, 1), (51971, 1)]) (.cons p2 (.cons p13 (.cons p1511 (.cons p51971 .nil)))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p6599 : Nat.Prime 6599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p923861 : Nat.Prime 923861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (6599, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6599 .nil)))) (by decide +kernel)
private theorem p24020387 : Nat.Prime 24020387 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (923861, 1)]) (.cons p2 (.cons p13 (.cons p923861 .nil))) (by decide +kernel)
private theorem p4083465791 : Nat.Prime 4083465791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (24020387, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p24020387 .nil)))) (by decide +kernel)
private theorem row15974 : Covered 15974 15975 :=
  one (certified_pair (j:=15974) (d:=189) p4083465413 p4083465791 (by decide +kernel))
private theorem p2231681 : Nat.Prime 2231681 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (11, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p317 .nil)))) (by decide +kernel)
private theorem p4083976231 : Nat.Prime 4083976231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (2231681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p2231681 .nil))))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4419889 : Nat.Prime 4419889 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 2), (761, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p761 .nil)))) (by decide +kernel)
private theorem p4083977437 : Nat.Prime 4083977437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (4419889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p4419889 .nil))))) (by decide +kernel)
private theorem row15975 : Covered 15975 15976 :=
  one (certified_pair (j:=15975) (d:=603) p4083976231 p4083977437 (by decide +kernel))
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p145874557 : Nat.Prime 145874557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (41, 1), (4297, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p4297 .nil))))) (by decide +kernel)
private theorem p4084487597 : Nat.Prime 4084487597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (145874557, 1)]) (.cons p2 (.cons p7 (.cons p145874557 .nil))) (by decide +kernel)
private theorem p29327 : Nat.Prime 29327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4084488599 : Nat.Prime 4084488599 :=
  certified_prime (a:=7) (f:=[(2, 1), (83, 1), (839, 1), (29327, 1)]) (.cons p2 (.cons p83 (.cons p839 (.cons p29327 .nil)))) (by decide +kernel)
private theorem row15976 : Covered 15976 15977 :=
  one (certified_pair (j:=15976) (d:=501) p4084487597 p4084488599 (by decide +kernel))
private theorem p63828109 : Nat.Prime 63828109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (37, 1), (15973, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p15973 .nil)))) (by decide +kernel)
private theorem p4084998977 : Nat.Prime 4084998977 :=
  certified_prime (a:=3) (f:=[(2, 6), (63828109, 1)]) (.cons p2 (.cons p63828109 .nil)) (by decide +kernel)
private theorem p352459 : Nat.Prime 352459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (61, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4084999811 : Nat.Prime 4084999811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (61, 1), (352459, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p61 (.cons p352459 .nil))))) (by decide +kernel)
private theorem row15977 : Covered 15977 15978 :=
  one (certified_pair (j:=15977) (d:=417) p4084998977 p4084999811 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p4085510323 : Nat.Prime 4085510323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (2267, 1), (4483, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p2267 (.cons p4483 .nil))))) (by decide +kernel)
private theorem p14293 : Nat.Prime 14293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p4085511121 : Nat.Prime 4085511121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (397, 1), (14293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397 (.cons p14293 .nil))))) (by decide +kernel)
private theorem row15978 : Covered 15978 15979 :=
  one (certified_pair (j:=15978) (d:=399) p4085510323 p4085511121 (by decide +kernel))
private theorem p12497 : Nat.Prime 12497 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p1674599 : Nat.Prime 1674599 :=
  certified_prime (a:=11) (f:=[(2, 1), (67, 1), (12497, 1)]) (.cons p2 (.cons p67 (.cons p12497 .nil))) (by decide +kernel)
private theorem p33491981 : Nat.Prime 33491981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (1674599, 1)]) (.cons p2 (.cons p5 (.cons p1674599 .nil))) (by decide +kernel)
private theorem p4086021683 : Nat.Prime 4086021683 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (33491981, 1)]) (.cons p2 (.cons p61 (.cons p33491981 .nil))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p4086022481 : Nat.Prime 4086022481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (859, 1), (1607, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p859 (.cons p1607 .nil))))) (by decide +kernel)
private theorem row15979 : Covered 15979 15980 :=
  one (certified_pair (j:=15979) (d:=399) p4086021683 p4086022481 (by decide +kernel))
private theorem p80191 : Nat.Prime 80191 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 6), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p72973811 : Nat.Prime 72973811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (80191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p80191 .nil))))) (by decide +kernel)
private theorem p4086533417 : Nat.Prime 4086533417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (72973811, 1)]) (.cons p2 (.cons p7 (.cons p72973811 .nil))) (by decide +kernel)
private theorem p16033 : Nat.Prime 16033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p96199 : Nat.Prime 96199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16033, 1)]) (.cons p2 (.cons p3 (.cons p16033 .nil))) (by decide +kernel)
private theorem p408653353 : Nat.Prime 408653353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (59, 1), (96199, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p96199 .nil)))) (by decide +kernel)
private theorem p4086533531 : Nat.Prime 4086533531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (408653353, 1)]) (.cons p2 (.cons p5 (.cons p408653353 .nil))) (by decide +kernel)
private theorem row15980 : Covered 15980 15981 :=
  one (certified_pair (j:=15980) (d:=57) p4086533417 p4086533531 (by decide +kernel))
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p24029 : Nat.Prime 24029 :=
  certified_prime (a:=2) (f:=[(2, 2), (6007, 1)]) (.cons p2 (.cons p6007 .nil)) (by decide +kernel)
private theorem p4087044553 : Nat.Prime 4087044553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (373, 1), (24029, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p373 (.cons p24029 .nil))))) (by decide +kernel)
private theorem p636017 : Nat.Prime 636017 :=
  certified_prime (a:=3) (f:=[(2, 4), (127, 1), (313, 1)]) (.cons p2 (.cons p127 (.cons p313 .nil))) (by decide +kernel)
private theorem p4087045243 : Nat.Prime 4087045243 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (7, 1), (17, 1), (636017, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p636017 .nil))))) (by decide +kernel)
private theorem row15981 : Covered 15981 15982 :=
  one (certified_pair (j:=15981) (d:=345) p4087044553 p4087045243 (by decide +kernel))
private theorem p127481 : Nat.Prime 127481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3187, 1)]) (.cons p2 (.cons p5 (.cons p3187 .nil))) (by decide +kernel)
private theorem p764887 : Nat.Prime 764887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127481, 1)]) (.cons p2 (.cons p3 (.cons p127481 .nil))) (by decide +kernel)
private theorem p4087556129 : Nat.Prime 4087556129 :=
  certified_prime (a:=3) (f:=[(2, 5), (167, 1), (764887, 1)]) (.cons p2 (.cons p167 (.cons p764887 .nil))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4087556579 : Nat.Prime 4087556579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (89, 1), (661, 1), (709, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p661 (.cons p709 .nil))))) (by decide +kernel)
private theorem row15982 : Covered 15982 15983 :=
  one (certified_pair (j:=15982) (d:=225) p4087556129 p4087556579 (by decide +kernel))
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p23767 : Nat.Prime 23767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p233 .nil)))) (by decide +kernel)
private theorem p4088066603 : Nat.Prime 4088066603 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (5059, 1), (23767, 1)]) (.cons p2 (.cons p17 (.cons p5059 (.cons p23767 .nil)))) (by decide +kernel)
private theorem p102201727 : Nat.Prime 102201727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (89, 1), (127, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p127 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p4088069081 : Nat.Prime 4088069081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (102201727, 1)]) (.cons p2 (.cons p5 (.cons p102201727 .nil))) (by decide +kernel)
private theorem row15983 : Covered 15983 15984 :=
  one (certified_pair (j:=15983) (d:=1239) p4088066603 p4088069081 (by decide +kernel))
private theorem p227143297 : Nat.Prime 227143297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (37, 1), (73, 2)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4088579347 : Nat.Prime 4088579347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (227143297, 1)]) (.cons p2 (.cons p3 (.cons p227143297 .nil))) (by decide +kernel)
private theorem p12168391 : Nat.Prime 12168391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p761 .nil)))))) (by decide +kernel)
private theorem p4088579377 : Nat.Prime 4088579377 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (12168391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12168391 .nil)))) (by decide +kernel)
private theorem row15984 : Covered 15984 15985 :=
  one (certified_pair (j:=15984) (d:=15) p4088579347 p4088579377 (by decide +kernel))
private theorem p15372521 : Nat.Prime 15372521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (113, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p113 (.cons p179 .nil))))) (by decide +kernel)
private theorem p4089090587 : Nat.Prime 4089090587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (15372521, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p15372521 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7863637 : Nat.Prime 7863637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (41, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p1453 .nil))))) (by decide +kernel)
private theorem p4089091241 : Nat.Prime 4089091241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (7863637, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p7863637 .nil)))) (by decide +kernel)
private theorem row15985 : Covered 15985 15986 :=
  one (certified_pair (j:=15985) (d:=327) p4089090587 p4089091241 (by decide +kernel))
private theorem p3287461 : Nat.Prime 3287461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (17, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p293 .nil)))))) (by decide +kernel)
private theorem p2044800743 : Nat.Prime 2044800743 :=
  certified_prime (a:=5) (f:=[(2, 1), (311, 1), (3287461, 1)]) (.cons p2 (.cons p311 (.cons p3287461 .nil))) (by decide +kernel)
private theorem p4089601487 : Nat.Prime 4089601487 :=
  certified_prime (a:=5) (f:=[(2, 1), (2044800743, 1)]) (.cons p2 (.cons p2044800743 .nil)) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10889 : Nat.Prime 10889 :=
  certified_prime (a:=3) (f:=[(2, 3), (1361, 1)]) (.cons p2 (.cons p1361 .nil)) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p93893 : Nat.Prime 93893 :=
  certified_prime (a:=2) (f:=[(2, 2), (23473, 1)]) (.cons p2 (.cons p23473 .nil)) (by decide +kernel)
private theorem p4089603509 : Nat.Prime 4089603509 :=
  certified_prime (a:=2) (f:=[(2, 2), (10889, 1), (93893, 1)]) (.cons p2 (.cons p10889 (.cons p93893 .nil))) (by decide +kernel)
private theorem row15986 : Covered 15986 15987 :=
  one (certified_pair (j:=15986) (d:=1011) p4089601487 p4089603509 (by decide +kernel))
private theorem p681685681 : Nat.Prime 681685681 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (41, 1), (73, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p4090114087 : Nat.Prime 4090114087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (681685681, 1)]) (.cons p2 (.cons p3 (.cons p681685681 .nil))) (by decide +kernel)
private theorem p147551 : Nat.Prime 147551 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 2), (13, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p9738367 : Nat.Prime 9738367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (147551, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p147551 .nil)))) (by decide +kernel)
private theorem p4090114141 : Nat.Prime 4090114141 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (9738367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9738367 .nil))))) (by decide +kernel)
private theorem row15987 : Covered 15987 15988 :=
  one (certified_pair (j:=15987) (d:=27) p4090114087 p4090114141 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p2045312273 : Nat.Prime 2045312273 :=
  certified_prime (a:=3) (f:=[(2, 4), (149, 1), (313, 1), (2741, 1)]) (.cons p2 (.cons p149 (.cons p313 (.cons p2741 .nil)))) (by decide +kernel)
private theorem p4090624547 : Nat.Prime 4090624547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2045312273, 1)]) (.cons p2 (.cons p2045312273 .nil)) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p59651 : Nat.Prime 59651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1193, 1)]) (.cons p2 (.cons p5 (.cons p1193 .nil))) (by decide +kernel)
private theorem p4090626977 : Nat.Prime 4090626977 :=
  certified_prime (a:=3) (f:=[(2, 5), (2143, 1), (59651, 1)]) (.cons p2 (.cons p2143 (.cons p59651 .nil))) (by decide +kernel)
private theorem row15988 : Covered 15988 15989 :=
  one (certified_pair (j:=15988) (d:=1215) p4090624547 p4090626977 (by decide +kernel))
private theorem p536191 : Nat.Prime 536191 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p293 .nil))))) (by decide +kernel)
private theorem p4091137331 : Nat.Prime 4091137331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (109, 1), (536191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p109 (.cons p536191 .nil))))) (by decide +kernel)
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p235231 : Nat.Prime 235231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7841 .nil)))) (by decide +kernel)
private theorem p4091137553 : Nat.Prime 4091137553 :=
  certified_prime (a:=3) (f:=[(2, 4), (1087, 1), (235231, 1)]) (.cons p2 (.cons p1087 (.cons p235231 .nil))) (by decide +kernel)
private theorem row15989 : Covered 15989 15990 :=
  one (certified_pair (j:=15989) (d:=111) p4091137331 p4091137553 (by decide +kernel))
private theorem p140897 : Nat.Prime 140897 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4091648881 : Nat.Prime 4091648881 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (140897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p140897 .nil))))) (by decide +kernel)
private theorem p227313857 : Nat.Prime 227313857 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (11, 1), (193, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p193 (.cons p239 .nil))))) (by decide +kernel)
private theorem p4091649427 : Nat.Prime 4091649427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (227313857, 1)]) (.cons p2 (.cons p3 (.cons p227313857 .nil))) (by decide +kernel)
private theorem row15990 : Covered 15990 15991 :=
  one (certified_pair (j:=15990) (d:=273) p4091648881 p4091649427 (by decide +kernel))
private theorem p1130431 : Nat.Prime 1130431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p769 .nil))))) (by decide +kernel)
private theorem p2046080111 : Nat.Prime 2046080111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (181, 1), (1130431, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p1130431 .nil)))) (by decide +kernel)
private theorem p4092160223 : Nat.Prime 4092160223 :=
  certified_prime (a:=5) (f:=[(2, 1), (2046080111, 1)]) (.cons p2 (.cons p2046080111 .nil)) (by decide +kernel)
private theorem p320401 : Nat.Prime 320401 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4092161573 : Nat.Prime 4092161573 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (103, 1), (320401, 1)]) (.cons p2 (.cons p31 (.cons p103 (.cons p320401 .nil)))) (by decide +kernel)
private theorem row15991 : Covered 15991 15992 :=
  one (certified_pair (j:=15991) (d:=675) p4092160223 p4092161573 (by decide +kernel))
private theorem p25579201 : Nat.Prime 25579201 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 2), (73, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4092672161 : Nat.Prime 4092672161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (25579201, 1)]) (.cons p2 (.cons p5 (.cons p25579201 .nil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p79829 : Nat.Prime 79829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2851, 1)]) (.cons p2 (.cons p7 (.cons p2851 .nil))) (by decide +kernel)
private theorem p292333799 : Nat.Prime 292333799 :=
  certified_prime (a:=7) (f:=[(2, 1), (1831, 1), (79829, 1)]) (.cons p2 (.cons p1831 (.cons p79829 .nil))) (by decide +kernel)
private theorem p4092673187 : Nat.Prime 4092673187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (292333799, 1)]) (.cons p2 (.cons p7 (.cons p292333799 .nil))) (by decide +kernel)
private theorem row15992 : Covered 15992 15993 :=
  one (certified_pair (j:=15992) (d:=513) p4092672161 p4092673187 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p4093184371 : Nat.Prime 4093184371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 4), (9319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p9319 .nil))))) (by decide +kernel)
private theorem p213721 : Nat.Prime 213721 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p137 .nil))))) (by decide +kernel)
private theorem p4093184593 : Nat.Prime 4093184593 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (213721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p213721 .nil))))) (by decide +kernel)
private theorem row15993 : Covered 15993 15994 :=
  one (certified_pair (j:=15993) (d:=111) p4093184371 p4093184593 (by decide +kernel))
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p4093696001 : Nat.Prime 4093696001 :=
  certified_prime (a:=13) (f:=[(2, 11), (5, 3), (15991, 1)]) (.cons p2 (.cons p5 (.cons p15991 .nil))) (by decide +kernel)
private theorem p78121 : Nat.Prime 78121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p4093696643 : Nat.Prime 4093696643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (197, 1), (78121, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p197 (.cons p78121 .nil))))) (by decide +kernel)
private theorem row15994 : Covered 15994 15995 :=
  one (certified_pair (j:=15994) (d:=321) p4093696001 p4093696643 (by decide +kernel))
private theorem p8711081 : Nat.Prime 8711081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (53, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p587 .nil))))) (by decide +kernel)
private theorem p4094208071 : Nat.Prime 4094208071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (47, 1), (8711081, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p8711081 .nil)))) (by decide +kernel)
private theorem p4094208317 : Nat.Prime 4094208317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (101, 1), (113, 1), (263, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p101 (.cons p113 (.cons p263 .nil)))))) (by decide +kernel)
private theorem row15995 : Covered 15995 15996 :=
  one (certified_pair (j:=15995) (d:=123) p4094208071 p4094208317 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p4094720029 : Nat.Prime 4094720029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (271, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p271 (.cons p3527 .nil)))))) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p72671 : Nat.Prime 72671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 2), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4094720167 : Nat.Prime 4094720167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9391, 1), (72671, 1)]) (.cons p2 (.cons p3 (.cons p9391 (.cons p72671 .nil)))) (by decide +kernel)
private theorem row15996 : Covered 15996 15997 :=
  one (certified_pair (j:=15996) (d:=69) p4094720029 p4094720167 (by decide +kernel))
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p204557 : Nat.Prime 204557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (4649, 1)]) (.cons p2 (.cons p11 (.cons p4649 .nil))) (by decide +kernel)
private theorem p5318483 : Nat.Prime 5318483 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (204557, 1)]) (.cons p2 (.cons p13 (.cons p204557 .nil))) (by decide +kernel)
private theorem p4095231911 : Nat.Prime 4095231911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (5318483, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p5318483 .nil))))) (by decide +kernel)
private theorem p664379 : Nat.Prime 664379 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p101 .nil))))) (by decide +kernel)
private theorem p4095232157 : Nat.Prime 4095232157 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (67, 1), (664379, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p664379 .nil)))) (by decide +kernel)
private theorem row15997 : Covered 15997 15998 :=
  one (certified_pair (j:=15997) (d:=123) p4095231911 p4095232157 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p13693 : Nat.Prime 13693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p54773 : Nat.Prime 54773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13693, 1)]) (.cons p2 (.cons p13693 .nil)) (by decide +kernel)
private theorem p109547 : Nat.Prime 109547 :=
  certified_prime (a:=2) (f:=[(2, 1), (54773, 1)]) (.cons p2 (.cons p54773 .nil)) (by decide +kernel)
private theorem p4095743237 : Nat.Prime 4095743237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (719, 1), (109547, 1)]) (.cons p2 (.cons p13 (.cons p719 (.cons p109547 .nil)))) (by decide +kernel)
private theorem p1518067 : Nat.Prime 1518067 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p4095744767 : Nat.Prime 4095744767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (71, 1), (1518067, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p1518067 .nil)))) (by decide +kernel)
private theorem row15998 : Covered 15998 15999 :=
  one (certified_pair (j:=15998) (d:=765) p4095743237 p4095744767 (by decide +kernel))
private theorem p136541861 : Nat.Prime 136541861 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (13, 2), (29, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p29 (.cons p199 .nil)))))) (by decide +kernel)
private theorem p4096255831 : Nat.Prime 4096255831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (136541861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p136541861 .nil)))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p52727 : Nat.Prime 52727 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (643, 1)]) (.cons p2 (.cons p41 (.cons p643 .nil))) (by decide +kernel)
private theorem p4112707 : Nat.Prime 4112707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (52727, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p52727 .nil)))) (by decide +kernel)
private theorem p4096256173 : Nat.Prime 4096256173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (83, 1), (4112707, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p4112707 .nil)))) (by decide +kernel)
private theorem row15999 : Covered 15999 16000 :=
  one (certified_pair (j:=15999) (d:=171) p4096255831 p4096256173 (by decide +kernel))
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p4096768031 : Nat.Prime 4096768031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (53, 1), (73, 1), (5573, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p53 (.cons p73 (.cons p5573 .nil)))))) (by decide +kernel)
private theorem p16001 : Nat.Prime 16001 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p32003 : Nat.Prime 32003 :=
  certified_prime (a:=2) (f:=[(2, 1), (16001, 1)]) (.cons p2 (.cons p16001 .nil)) (by decide +kernel)
private theorem p4096768037 : Nat.Prime 4096768037 :=
  certified_prime (a:=2) (f:=[(2, 2), (32003, 2)]) (.cons p2 (.cons p32003 .nil)) (by decide +kernel)
private theorem row16000 : Covered 16000 16001 :=
  one (certified_pair (j:=16000) (d:=3) p4096768031 p4096768037 (by decide +kernel))
private theorem p54941 : Nat.Prime 54941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4097280017 : Nat.Prime 4097280017 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (79, 1), (54941, 1)]) (.cons p2 (.cons p59 (.cons p79 (.cons p54941 .nil)))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p123479 : Nat.Prime 123479 :=
  certified_prime (a:=11) (f:=[(2, 1), (107, 1), (577, 1)]) (.cons p2 (.cons p107 (.cons p577 .nil))) (by decide +kernel)
private theorem p4097280179 : Nat.Prime 4097280179 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (353, 1), (123479, 1)]) (.cons p2 (.cons p47 (.cons p353 (.cons p123479 .nil)))) (by decide +kernel)
private theorem row16001 : Covered 16001 16002 :=
  one (certified_pair (j:=16001) (d:=81) p4097280017 p4097280179 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p14657 : Nat.Prime 14657 :=
  certified_prime (a:=3) (f:=[(2, 6), (229, 1)]) (.cons p2 (.cons p229 .nil)) (by decide +kernel)
private theorem p87943 : Nat.Prime 87943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14657, 1)]) (.cons p2 (.cons p3 (.cons p14657 .nil))) (by decide +kernel)
private theorem p4097792029 : Nat.Prime 4097792029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (11, 1), (353, 1), (87943, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p353 (.cons p87943 .nil))))) (by decide +kernel)
private theorem p1089259 : Nat.Prime 1089259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (59, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p181 .nil))))) (by decide +kernel)
private theorem p4097792359 : Nat.Prime 4097792359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (1089259, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p1089259 .nil))))) (by decide +kernel)
private theorem row16002 : Covered 16002 16003 :=
  one (certified_pair (j:=16002) (d:=165) p4097792029 p4097792359 (by decide +kernel))
private theorem p92221 : Nat.Prime 92221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2028863 : Nat.Prime 2028863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (92221, 1)]) (.cons p2 (.cons p11 (.cons p92221 .nil))) (by decide +kernel)
private theorem p4057727 : Nat.Prime 4057727 :=
  certified_prime (a:=5) (f:=[(2, 1), (2028863, 1)]) (.cons p2 (.cons p2028863 .nil)) (by decide +kernel)
private theorem p4098304271 : Nat.Prime 4098304271 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (101, 1), (4057727, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p4057727 .nil)))) (by decide +kernel)
private theorem p62869 : Nat.Prime 62869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4098304373 : Nat.Prime 4098304373 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (379, 1), (62869, 1)]) (.cons p2 (.cons p43 (.cons p379 (.cons p62869 .nil)))) (by decide +kernel)
private theorem row16003 : Covered 16003 16004 :=
  one (certified_pair (j:=16003) (d:=51) p4098304271 p4098304373 (by decide +kernel))
private theorem p18313 : Nat.Prime 18313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p2049407831 : Nat.Prime 2049407831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 2), (31, 1), (18313, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p18313 .nil))))) (by decide +kernel)
private theorem p4098815663 : Nat.Prime 4098815663 :=
  certified_prime (a:=5) (f:=[(2, 1), (2049407831, 1)]) (.cons p2 (.cons p2049407831 .nil)) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2411069 : Nat.Prime 2411069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (1481, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p4098817301 : Nat.Prime 4098817301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (2411069, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2411069 .nil)))) (by decide +kernel)
private theorem row16004 : Covered 16004 16005 :=
  one (certified_pair (j:=16004) (d:=819) p4098815663 p4098817301 (by decide +kernel))
private theorem p4099328509 : Nat.Prime 4099328509 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (11, 2), (19, 1), (139, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p139 (.cons p1069 .nil)))))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p4099328839 : Nat.Prime 4099328839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 6), (11, 1), (233, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 (.cons p1097 .nil))))) (by decide +kernel)
private theorem row16005 : Covered 16005 16006 :=
  one (certified_pair (j:=16005) (d:=165) p4099328509 p4099328839 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p728731 : Nat.Prime 728731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (2699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2699 .nil)))) (by decide +kernel)
private theorem p4099840607 : Nat.Prime 4099840607 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (97, 1), (728731, 1)]) (.cons p2 (.cons p29 (.cons p97 (.cons p728731 .nil)))) (by decide +kernel)
private theorem p4099841189 : Nat.Prime 4099841189 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (577, 1), (18313, 1)]) (.cons p2 (.cons p97 (.cons p577 (.cons p18313 .nil)))) (by decide +kernel)
private theorem row16006 : Covered 16006 16007 :=
  one (certified_pair (j:=16006) (d:=291) p4099840607 p4099841189 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p4100352251 : Nat.Prime 4100352251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (3851, 1), (4259, 1)]) (.cons p2 (.cons p5 (.cons p3851 (.cons p4259 .nil)))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p512544257 : Nat.Prime 512544257 :=
  certified_prime (a:=6) (f:=[(2, 9), (7, 1), (83, 1), (1723, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p4100354057 : Nat.Prime 4100354057 :=
  certified_prime (a:=3) (f:=[(2, 3), (512544257, 1)]) (.cons p2 (.cons p512544257 .nil)) (by decide +kernel)
private theorem row16007 : Covered 16007 16008 :=
  one (certified_pair (j:=16007) (d:=903) p4100352251 p4100354057 (by decide +kernel))
private theorem p5138929 : Nat.Prime 5138929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (127, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p281 .nil)))) (by decide +kernel)
private theorem p4100865343 : Nat.Prime 4100865343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (5138929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p5138929 .nil))))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p91009 : Nat.Prime 91009 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p4100865541 : Nat.Prime 4100865541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (751, 1), (91009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p751 (.cons p91009 .nil))))) (by decide +kernel)
private theorem row16008 : Covered 16008 16009 :=
  one (certified_pair (j:=16008) (d:=99) p4100865343 p4100865541 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p4101377057 : Nat.Prime 4101377057 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1721, 1), (10639, 1)]) (.cons p2 (.cons p7 (.cons p1721 (.cons p10639 .nil)))) (by decide +kernel)
private theorem p128168077 : Nat.Prime 128168077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (311, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p311 (.cons p563 .nil))))) (by decide +kernel)
private theorem p2050689233 : Nat.Prime 2050689233 :=
  certified_prime (a:=3) (f:=[(2, 4), (128168077, 1)]) (.cons p2 (.cons p128168077 .nil)) (by decide +kernel)
private theorem p4101378467 : Nat.Prime 4101378467 :=
  certified_prime (a:=2) (f:=[(2, 1), (2050689233, 1)]) (.cons p2 (.cons p2050689233 .nil)) (by decide +kernel)
private theorem row16009 : Covered 16009 16010 :=
  one (certified_pair (j:=16009) (d:=705) p4101377057 p4101378467 (by decide +kernel))
private theorem p17321 : Nat.Prime 17321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p433 .nil))) (by decide +kernel)
private theorem p4101889937 : Nat.Prime 4101889937 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 2), (41, 1), (17321, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p17321 .nil)))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p6287 : Nat.Prime 6287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p449 .nil))) (by decide +kernel)
private theorem p410189029 : Nat.Prime 410189029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5437, 1), (6287, 1)]) (.cons p2 (.cons p3 (.cons p5437 (.cons p6287 .nil)))) (by decide +kernel)
private theorem p4101890291 : Nat.Prime 4101890291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (410189029, 1)]) (.cons p2 (.cons p5 (.cons p410189029 .nil))) (by decide +kernel)
private theorem row16010 : Covered 16010 16011 :=
  one (certified_pair (j:=16010) (d:=177) p4101889937 p4101890291 (by decide +kernel))
private theorem p63793 : Nat.Prime 63793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p2934479 : Nat.Prime 2934479 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (63793, 1)]) (.cons p2 (.cons p23 (.cons p63793 .nil))) (by decide +kernel)
private theorem p4102401643 : Nat.Prime 4102401643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (233, 1), (2934479, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p2934479 .nil)))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p50587 : Nat.Prime 50587 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (8431, 1)]) (.cons p2 (.cons p3 (.cons p8431 .nil))) (by decide +kernel)
private theorem p4102403353 : Nat.Prime 4102403353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (109, 1), (50587, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p109 (.cons p50587 .nil))))) (by decide +kernel)
private theorem row16011 : Covered 16011 16012 :=
  one (certified_pair (j:=16011) (d:=855) p4102401643 p4102403353 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p13337 : Nat.Prime 13337 :=
  certified_prime (a:=3) (f:=[(2, 3), (1667, 1)]) (.cons p2 (.cons p1667 .nil)) (by decide +kernel)
private theorem p153817 : Nat.Prime 153817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p4102914659 : Nat.Prime 4102914659 :=
  certified_prime (a:=2) (f:=[(2, 1), (13337, 1), (153817, 1)]) (.cons p2 (.cons p13337 (.cons p153817 .nil))) (by decide +kernel)
private theorem p506783 : Nat.Prime 506783 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 2), (479, 1)]) (.cons p2 (.cons p23 (.cons p479 .nil))) (by decide +kernel)
private theorem p4102915169 : Nat.Prime 4102915169 :=
  certified_prime (a:=7) (f:=[(2, 5), (11, 1), (23, 1), (506783, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p506783 .nil)))) (by decide +kernel)
private theorem row16012 : Covered 16012 16013 :=
  one (certified_pair (j:=16012) (d:=255) p4102914659 p4102915169 (by decide +kernel))
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p4103427161 : Nat.Prime 4103427161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (1823, 1), (8039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1823 (.cons p8039 .nil))))) (by decide +kernel)
private theorem p50087 : Nat.Prime 50087 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (317, 1)]) (.cons p2 (.cons p79 (.cons p317 .nil))) (by decide +kernel)
private theorem p4103427563 : Nat.Prime 4103427563 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (137, 1), (50087, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p137 (.cons p50087 .nil))))) (by decide +kernel)
private theorem row16013 : Covered 16013 16014 :=
  one (certified_pair (j:=16013) (d:=201) p4103427161 p4103427563 (by decide +kernel))
private theorem p120889 : Nat.Prime 120889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4103939773 : Nat.Prime 4103939773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (41, 1), (120889, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p120889 .nil))))) (by decide +kernel)
private theorem p4103939911 : Nat.Prime 4103939911 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (23, 1), (151, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p23 (.cons p151 (.cons p331 .nil)))))))) (by decide +kernel)
private theorem row16014 : Covered 16014 16015 :=
  one (certified_pair (j:=16014) (d:=69) p4103939773 p4103939911 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p100363 : Nat.Prime 100363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p389 .nil)))) (by decide +kernel)
private theorem p602179 : Nat.Prime 602179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (100363, 1)]) (.cons p2 (.cons p3 (.cons p100363 .nil))) (by decide +kernel)
private theorem p28904593 : Nat.Prime 28904593 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (602179, 1)]) (.cons p2 (.cons p3 (.cons p602179 .nil))) (by decide +kernel)
private theorem p4104452207 : Nat.Prime 4104452207 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (28904593, 1)]) (.cons p2 (.cons p71 (.cons p28904593 .nil))) (by decide +kernel)
private theorem p30977 : Nat.Prime 30977 :=
  certified_prime (a:=3) (f:=[(2, 8), (11, 2)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p4104452501 : Nat.Prime 4104452501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 4), (53, 1), (30977, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p30977 .nil)))) (by decide +kernel)
private theorem row16015 : Covered 16015 16016 :=
  one (certified_pair (j:=16015) (d:=147) p4104452207 p4104452501 (by decide +kernel))
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p318313 : Nat.Prime 318313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (4421, 1)]) (.cons p2 (.cons p3 (.cons p4421 .nil))) (by decide +kernel)
private theorem p39470813 : Nat.Prime 39470813 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (318313, 1)]) (.cons p2 (.cons p31 (.cons p318313 .nil))) (by decide +kernel)
private theorem p4104964553 : Nat.Prime 4104964553 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (39470813, 1)]) (.cons p2 (.cons p13 (.cons p39470813 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p4104965243 : Nat.Prime 4104965243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (787, 1), (7927, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p787 (.cons p7927 .nil))))) (by decide +kernel)
private theorem row16016 : Covered 16016 16017 :=
  one (certified_pair (j:=16016) (d:=345) p4104964553 p4104965243 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p4105477111 : Nat.Prime 4105477111 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (3167, 1), (6173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3167 (.cons p6173 .nil)))))) (by decide +kernel)
private theorem p78649 : Nat.Prime 78649 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p113 .nil)))) (by decide +kernel)
private theorem p114041051 : Nat.Prime 114041051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1), (78649, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p78649 .nil)))) (by decide +kernel)
private theorem p4105477837 : Nat.Prime 4105477837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (114041051, 1)]) (.cons p2 (.cons p3 (.cons p114041051 .nil))) (by decide +kernel)
private theorem row16017 : Covered 16017 16018 :=
  one (certified_pair (j:=16017) (d:=363) p4105477111 p4105477837 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p754223 : Nat.Prime 754223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (3169, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p3169 .nil)))) (by decide +kernel)
private theorem p4105990013 : Nat.Prime 4105990013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1361, 1), (754223, 1)]) (.cons p2 (.cons p1361 (.cons p754223 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p36677 : Nat.Prime 36677 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (173, 1)]) (.cons p2 (.cons p53 (.cons p173 .nil))) (by decide +kernel)
private theorem p4105990151 : Nat.Prime 4105990151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (2239, 1), (36677, 1)]) (.cons p2 (.cons p5 (.cons p2239 (.cons p36677 .nil)))) (by decide +kernel)
private theorem row16018 : Covered 16018 16019 :=
  one (certified_pair (j:=16018) (d:=69) p4105990013 p4105990151 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p4106502443 : Nat.Prime 4106502443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (233, 1), (757, 1), (1663, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p757 (.cons p1663 .nil))))) (by decide +kernel)
private theorem p8627 : Nat.Prime 8627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p19 (.cons p227 .nil))) (by decide +kernel)
private theorem p120779 : Nat.Prime 120779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8627, 1)]) (.cons p2 (.cons p7 (.cons p8627 .nil))) (by decide +kernel)
private theorem p241559 : Nat.Prime 241559 :=
  certified_prime (a:=13) (f:=[(2, 1), (120779, 1)]) (.cons p2 (.cons p120779 .nil)) (by decide +kernel)
private theorem p4106503001 : Nat.Prime 4106503001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (17, 1), (241559, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p241559 .nil)))) (by decide +kernel)
private theorem row16019 : Covered 16019 16020 :=
  one (certified_pair (j:=16019) (d:=279) p4106502443 p4106503001 (by decide +kernel))
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p12445501 : Nat.Prime 12445501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (8297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8297 .nil)))) (by decide +kernel)
private theorem p4107015331 : Nat.Prime 4107015331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (12445501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p12445501 .nil))))) (by decide +kernel)
private theorem p42781411 : Nat.Prime 42781411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (89, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p4107015457 : Nat.Prime 4107015457 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (42781411, 1)]) (.cons p2 (.cons p3 (.cons p42781411 .nil))) (by decide +kernel)
private theorem row16020 : Covered 16020 16021 :=
  one (certified_pair (j:=16020) (d:=63) p4107015331 p4107015457 (by decide +kernel))
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p43697107 : Nat.Prime 43697107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (61, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p2341 .nil))))) (by decide +kernel)
private theorem p4107528059 : Nat.Prime 4107528059 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (43697107, 1)]) (.cons p2 (.cons p47 (.cons p43697107 .nil))) (by decide +kernel)
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p122921 : Nat.Prime 122921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p4107528137 : Nat.Prime 4107528137 :=
  certified_prime (a:=3) (f:=[(2, 3), (4177, 1), (122921, 1)]) (.cons p2 (.cons p4177 (.cons p122921 .nil))) (by decide +kernel)
private theorem row16021 : Covered 16021 16022 :=
  one (certified_pair (j:=16021) (d:=39) p4107528059 p4107528137 (by decide +kernel))
private theorem p365419 : Nat.Prime 365419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (67, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p101 .nil)))) (by decide +kernel)
private theorem p4108040399 : Nat.Prime 4108040399 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (11, 1), (73, 1), (365419, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 (.cons p365419 .nil))))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9422113 : Nat.Prime 9422113 :=
  certified_prime (a:=43) (f:=[(2, 5), (3, 1), (7, 2), (2003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p4108041269 : Nat.Prime 4108041269 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (9422113, 1)]) (.cons p2 (.cons p109 (.cons p9422113 .nil))) (by decide +kernel)
private theorem row16022 : Covered 16022 16023 :=
  one (certified_pair (j:=16022) (d:=435) p4108040399 p4108041269 (by decide +kernel))
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4108553401 : Nat.Prime 4108553401 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (239, 1), (4093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p239 (.cons p4093 .nil)))))) (by decide +kernel)
private theorem p9924043 : Nat.Prime 9924043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (263, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p263 (.cons p331 .nil))))) (by decide +kernel)
private theorem p4108553803 : Nat.Prime 4108553803 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (9924043, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p9924043 .nil)))) (by decide +kernel)
private theorem row16023 : Covered 16023 16024 :=
  one (certified_pair (j:=16023) (d:=201) p4108553401 p4108553803 (by decide +kernel))
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p4109066363 : Nat.Prime 4109066363 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (53, 1), (179, 1), (12739, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p179 (.cons p12739 .nil))))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p62753 : Nat.Prime 62753 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p4109066441 : Nat.Prime 4109066441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1637, 1), (62753, 1)]) (.cons p2 (.cons p5 (.cons p1637 (.cons p62753 .nil)))) (by decide +kernel)
private theorem row16024 : Covered 16024 16025 :=
  one (certified_pair (j:=16024) (d:=39) p4109066363 p4109066441 (by decide +kernel))
private theorem p9557161 : Nat.Prime 9557161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (73, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p1091 .nil))))) (by decide +kernel)
private theorem p4109579231 : Nat.Prime 4109579231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (9557161, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p9557161 .nil)))) (by decide +kernel)
private theorem p4109579237 : Nat.Prime 4109579237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (19, 2), (241, 2)]) (.cons p2 (.cons p7 (.cons p19 (.cons p241 .nil)))) (by decide +kernel)
private theorem row16025 : Covered 16025 16026 :=
  one (certified_pair (j:=16025) (d:=3) p4109579231 p4109579237 (by decide +kernel))
private theorem p12017813 : Nat.Prime 12017813 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (107, 1), (653, 1)]) (.cons p2 (.cons p43 (.cons p107 (.cons p653 .nil)))) (by decide +kernel)
private theorem p4110092047 : Nat.Prime 4110092047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (12017813, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p12017813 .nil)))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p3531007 : Nat.Prime 3531007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (2843, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2843 .nil)))) (by decide +kernel)
private theorem p4110092149 : Nat.Prime 4110092149 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (97, 1), (3531007, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p3531007 .nil)))) (by decide +kernel)
private theorem row16026 : Covered 16026 16027 :=
  one (certified_pair (j:=16026) (d:=51) p4110092047 p4110092149 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p40009 : Nat.Prime 40009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p1667 .nil))) (by decide +kernel)
private theorem p4110604679 : Nat.Prime 4110604679 :=
  certified_prime (a:=11) (f:=[(2, 1), (47, 1), (1093, 1), (40009, 1)]) (.cons p2 (.cons p47 (.cons p1093 (.cons p40009 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p16883 : Nat.Prime 16883 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p23 (.cons p367 .nil))) (by decide +kernel)
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p60869 : Nat.Prime 60869 :=
  certified_prime (a:=2) (f:=[(2, 2), (15217, 1)]) (.cons p2 (.cons p15217 .nil)) (by decide +kernel)
private theorem p4110605309 : Nat.Prime 4110605309 :=
  certified_prime (a:=2) (f:=[(2, 2), (16883, 1), (60869, 1)]) (.cons p2 (.cons p16883 (.cons p60869 .nil))) (by decide +kernel)
private theorem row16027 : Covered 16027 16028 :=
  one (certified_pair (j:=16027) (d:=315) p4110604679 p4110605309 (by decide +kernel))
private theorem p22853 : Nat.Prime 22853 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (197, 1)]) (.cons p2 (.cons p29 (.cons p197 .nil))) (by decide +kernel)
private theorem p4111117583 : Nat.Prime 4111117583 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (37, 1), (22853, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p37 (.cons p22853 .nil)))))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p4111118261 : Nat.Prime 4111118261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (1361, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p1361 (.cons p1697 .nil))))) (by decide +kernel)
private theorem row16028 : Covered 16028 16029 :=
  one (certified_pair (j:=16028) (d:=339) p4111117583 p4111118261 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4111630417 : Nat.Prime 4111630417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (43, 1), (389, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p389 (.cons p569 .nil))))) (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p4111631347 : Nat.Prime 4111631347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (1831, 1), (7963, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1831 (.cons p7963 .nil))))) (by decide +kernel)
private theorem row16029 : Covered 16029 16030 :=
  one (certified_pair (j:=16029) (d:=465) p4111630417 p4111631347 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p24763 : Nat.Prime 24763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p4127 .nil))) (by decide +kernel)
private theorem p4112143781 : Nat.Prime 4112143781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 2), (23, 1), (24763, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p24763 .nil))))) (by decide +kernel)
private theorem p5541973 : Nat.Prime 5541973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (67, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p67 (.cons p113 .nil))))) (by decide +kernel)
private theorem p4112143967 : Nat.Prime 4112143967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (5541973, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p5541973 .nil)))) (by decide +kernel)
private theorem row16030 : Covered 16030 16031 :=
  one (certified_pair (j:=16030) (d:=93) p4112143781 p4112143967 (by decide +kernel))
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p4112656307 : Nat.Prime 4112656307 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1), (431, 1), (4211, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p431 (.cons p4211 .nil))))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18253 : Nat.Prime 18253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p109519 : Nat.Prime 109519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18253, 1)]) (.cons p2 (.cons p3 (.cons p18253 .nil))) (by decide +kernel)
private theorem p4112657489 : Nat.Prime 4112657489 :=
  certified_prime (a:=3) (f:=[(2, 4), (2347, 1), (109519, 1)]) (.cons p2 (.cons p2347 (.cons p109519 .nil))) (by decide +kernel)
private theorem row16031 : Covered 16031 16032 :=
  one (certified_pair (j:=16031) (d:=591) p4112656307 p4112657489 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p4113169867 : Nat.Prime 4113169867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (4133, 1), (4253, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4133 (.cons p4253 .nil))))) (by decide +kernel)
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p212897 : Nat.Prime 212897 :=
  certified_prime (a:=3) (f:=[(2, 5), (6653, 1)]) (.cons p2 (.cons p6653 .nil)) (by decide +kernel)
private theorem p4113170041 : Nat.Prime 4113170041 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (23, 1), (212897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p212897 .nil)))))) (by decide +kernel)
private theorem row16032 : Covered 16032 16033 :=
  one (certified_pair (j:=16032) (d:=87) p4113169867 p4113170041 (by decide +kernel))
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p3866243 : Nat.Prime 3866243 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (6689, 1)]) (.cons p2 (.cons p17 (.cons p6689 .nil))) (by decide +kernel)
private theorem p4113682553 : Nat.Prime 4113682553 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (19, 1), (3866243, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3866243 .nil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p4113683531 : Nat.Prime 4113683531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (5189, 1), (7207, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5189 (.cons p7207 .nil))))) (by decide +kernel)
private theorem row16033 : Covered 16033 16034 :=
  one (certified_pair (j:=16033) (d:=489) p4113682553 p4113683531 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p11131 : Nat.Prime 11131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4114195697 : Nat.Prime 4114195697 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (1777, 1), (11131, 1)]) (.cons p2 (.cons p13 (.cons p1777 (.cons p11131 .nil)))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p58321 : Nat.Prime 58321 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 6), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2057098313 : Nat.Prime 2057098313 :=
  certified_prime (a:=3) (f:=[(2, 3), (4409, 1), (58321, 1)]) (.cons p2 (.cons p4409 (.cons p58321 .nil))) (by decide +kernel)
private theorem p4114196627 : Nat.Prime 4114196627 :=
  certified_prime (a:=2) (f:=[(2, 1), (2057098313, 1)]) (.cons p2 (.cons p2057098313 .nil)) (by decide +kernel)
private theorem row16034 : Covered 16034 16035 :=
  one (certified_pair (j:=16034) (d:=465) p4114195697 p4114196627 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p308773 : Nat.Prime 308773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p4114708999 : Nat.Prime 4114708999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1), (308773, 1)]) (.cons p2 (.cons p3 (.cons p2221 (.cons p308773 .nil)))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4340411 : Nat.Prime 4340411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (241, 1), (1801, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p1801 .nil)))) (by decide +kernel)
private theorem p4114709629 : Nat.Prime 4114709629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (4340411, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p4340411 .nil)))) (by decide +kernel)
private theorem row16035 : Covered 16035 16036 :=
  one (certified_pair (j:=16035) (d:=315) p4114708999 p4114709629 (by decide +kernel))
private theorem p328063 : Nat.Prime 328063 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 1), (73, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p107 .nil))))) (by decide +kernel)
private theorem p4115222273 : Nat.Prime 4115222273 :=
  certified_prime (a:=5) (f:=[(2, 8), (7, 2), (328063, 1)]) (.cons p2 (.cons p7 (.cons p328063 .nil))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p50423 : Nat.Prime 50423 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1483, 1)]) (.cons p2 (.cons p17 (.cons p1483 .nil))) (by decide +kernel)
private theorem p4115222723 : Nat.Prime 4115222723 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (43, 1), (73, 1), (50423, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p73 (.cons p50423 .nil))))) (by decide +kernel)
private theorem row16036 : Covered 16036 16037 :=
  one (certified_pair (j:=16036) (d:=225) p4115222273 p4115222723 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p56209 : Nat.Prime 56209 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p4115735399 : Nat.Prime 4115735399 :=
  certified_prime (a:=17) (f:=[(2, 1), (31, 1), (1181, 1), (56209, 1)]) (.cons p2 (.cons p31 (.cons p1181 (.cons p56209 .nil)))) (by decide +kernel)
private theorem p35480483 : Nat.Prime 35480483 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 2), (3329, 1)]) (.cons p2 (.cons p73 (.cons p3329 .nil))) (by decide +kernel)
private theorem p4115736029 : Nat.Prime 4115736029 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (35480483, 1)]) (.cons p2 (.cons p29 (.cons p35480483 .nil))) (by decide +kernel)
private theorem row16037 : Covered 16037 16038 :=
  one (certified_pair (j:=16037) (d:=315) p4115735399 p4115736029 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p55631 : Nat.Prime 55631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (5563, 1)]) (.cons p2 (.cons p5 (.cons p5563 .nil))) (by decide +kernel)
private theorem p4116248953 : Nat.Prime 4116248953 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (3083, 1), (55631, 1)]) (.cons p2 (.cons p3 (.cons p3083 (.cons p55631 .nil)))) (by decide +kernel)
private theorem p679249 : Nat.Prime 679249 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (53, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p89 .nil)))) (by decide +kernel)
private theorem p137208299 : Nat.Prime 137208299 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (679249, 1)]) (.cons p2 (.cons p101 (.cons p679249 .nil))) (by decide +kernel)
private theorem p4116248971 : Nat.Prime 4116248971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (137208299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137208299 .nil)))) (by decide +kernel)
private theorem row16038 : Covered 16038 16039 :=
  one (certified_pair (j:=16038) (d:=9) p4116248953 p4116248971 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p196111 : Nat.Prime 196111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p4116762113 : Nat.Prime 4116762113 :=
  certified_prime (a:=3) (f:=[(2, 9), (41, 1), (196111, 1)]) (.cons p2 (.cons p41 (.cons p196111 .nil))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p103177 : Nat.Prime 103177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p58810891 : Nat.Prime 58810891 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (103177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p103177 .nil))))) (by decide +kernel)
private theorem p4116762371 : Nat.Prime 4116762371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (58810891, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p58810891 .nil)))) (by decide +kernel)
private theorem row16039 : Covered 16039 16040 :=
  one (certified_pair (j:=16039) (d:=129) p4116762113 p4116762371 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p4117275359 : Nat.Prime 4117275359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (271, 1), (883, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p271 (.cons p883 (.cons p1229 .nil))))) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p4117275749 : Nat.Prime 4117275749 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (3067, 1), (3079, 1)]) (.cons p2 (.cons p109 (.cons p3067 (.cons p3079 .nil)))) (by decide +kernel)
private theorem row16040 : Covered 16040 16041 :=
  one (certified_pair (j:=16040) (d:=195) p4117275359 p4117275749 (by decide +kernel))
private theorem p9661 : Nat.Prime 9661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p4117788709 : Nat.Prime 4117788709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (3229, 1), (9661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3229 (.cons p9661 .nil))))) (by decide +kernel)
private theorem p22138651 : Nat.Prime 22138651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (23, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p4117789087 : Nat.Prime 4117789087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (22138651, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p22138651 .nil)))) (by decide +kernel)
private theorem row16041 : Covered 16041 16042 :=
  one (certified_pair (j:=16041) (d:=189) p4117788709 p4117789087 (by decide +kernel))
private theorem p106427 : Nat.Prime 106427 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (419, 1)]) (.cons p2 (.cons p127 (.cons p419 .nil))) (by decide +kernel)
private theorem p1489979 : Nat.Prime 1489979 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (106427, 1)]) (.cons p2 (.cons p7 (.cons p106427 .nil))) (by decide +kernel)
private theorem p2059150979 : Nat.Prime 2059150979 :=
  certified_prime (a:=2) (f:=[(2, 1), (691, 1), (1489979, 1)]) (.cons p2 (.cons p691 (.cons p1489979 .nil))) (by decide +kernel)
private theorem p4118301959 : Nat.Prime 4118301959 :=
  certified_prime (a:=7) (f:=[(2, 1), (2059150979, 1)]) (.cons p2 (.cons p2059150979 .nil)) (by decide +kernel)
private theorem p5199877 : Nat.Prime 5199877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (11, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p1029575647 : Nat.Prime 1029575647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (5199877, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5199877 .nil)))) (by decide +kernel)
private theorem p4118302589 : Nat.Prime 4118302589 :=
  certified_prime (a:=2) (f:=[(2, 2), (1029575647, 1)]) (.cons p2 (.cons p1029575647 .nil)) (by decide +kernel)
private theorem row16042 : Covered 16042 16043 :=
  one (certified_pair (j:=16042) (d:=315) p4118301959 p4118302589 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p50229451 : Nat.Prime 50229451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (29, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p4118814983 : Nat.Prime 4118814983 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (50229451, 1)]) (.cons p2 (.cons p41 (.cons p50229451 .nil))) (by decide +kernel)
private theorem p4118816381 : Nat.Prime 4118816381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (61, 1), (307, 1), (1571, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p307 (.cons p1571 .nil)))))) (by decide +kernel)
private theorem row16043 : Covered 16043 16044 :=
  one (certified_pair (j:=16043) (d:=699) p4118814983 p4118816381 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6703 : Nat.Prime 6703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p4119328651 : Nat.Prime 4119328651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (241, 1), (6703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p241 (.cons p6703 .nil)))))) (by decide +kernel)
private theorem p11743 : Nat.Prime 11743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p70459 : Nat.Prime 70459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11743, 1)]) (.cons p2 (.cons p3 (.cons p11743 .nil))) (by decide +kernel)
private theorem p281837 : Nat.Prime 281837 :=
  certified_prime (a:=2) (f:=[(2, 2), (70459, 1)]) (.cons p2 (.cons p70459 .nil)) (by decide +kernel)
private theorem p4119329593 : Nat.Prime 4119329593 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (29, 1), (281837, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p281837 .nil))))) (by decide +kernel)
private theorem row16044 : Covered 16044 16045 :=
  one (certified_pair (j:=16044) (d:=471) p4119328651 p4119329593 (by decide +kernel))
private theorem p8971 : Nat.Prime 8971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p9581029 : Nat.Prime 9581029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1), (8971, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p8971 .nil)))) (by decide +kernel)
private theorem p4119842471 : Nat.Prime 4119842471 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (43, 1), (9581029, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p9581029 .nil)))) (by decide +kernel)
private theorem p7937 : Nat.Prime 7937 :=
  certified_prime (a:=3) (f:=[(2, 8), (31, 1)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p4119842717 : Nat.Prime 4119842717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (251, 1), (7937, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p251 (.cons p7937 .nil))))) (by decide +kernel)
private theorem row16045 : Covered 16045 16046 :=
  one (certified_pair (j:=16045) (d:=123) p4119842471 p4119842717 (by decide +kernel))
private theorem p87697 : Nat.Prime 87697 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 3), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4120355849 : Nat.Prime 4120355849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (839, 1), (87697, 1)]) (.cons p2 (.cons p7 (.cons p839 (.cons p87697 .nil)))) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p1722557 : Nat.Prime 1722557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (3559, 1)]) (.cons p2 (.cons p11 (.cons p3559 .nil))) (by decide +kernel)
private theorem p2060178173 : Nat.Prime 2060178173 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (1722557, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p1722557 .nil)))) (by decide +kernel)
private theorem p4120356347 : Nat.Prime 4120356347 :=
  certified_prime (a:=2) (f:=[(2, 1), (2060178173, 1)]) (.cons p2 (.cons p2060178173 .nil)) (by decide +kernel)
private theorem row16046 : Covered 16046 16047 :=
  one (certified_pair (j:=16046) (d:=249) p4120355849 p4120356347 (by decide +kernel))
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p36251 : Nat.Prime 36251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p4120868677 : Nat.Prime 4120868677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9473, 1), (36251, 1)]) (.cons p2 (.cons p3 (.cons p9473 (.cons p36251 .nil)))) (by decide +kernel)
private theorem p45787451 : Nat.Prime 45787451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (947, 1), (967, 1)]) (.cons p2 (.cons p5 (.cons p947 (.cons p967 .nil)))) (by decide +kernel)
private theorem p4120870591 : Nat.Prime 4120870591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (45787451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p45787451 .nil)))) (by decide +kernel)
private theorem row16047 : Covered 16047 16048 :=
  one (certified_pair (j:=16047) (d:=957) p4120868677 p4120870591 (by decide +kernel))
private theorem p321983 : Nat.Prime 321983 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (809, 1)]) (.cons p2 (.cons p199 (.cons p809 .nil))) (by decide +kernel)
private theorem p10303457 : Nat.Prime 10303457 :=
  certified_prime (a:=3) (f:=[(2, 5), (321983, 1)]) (.cons p2 (.cons p321983 .nil)) (by decide +kernel)
private theorem p2060691401 : Nat.Prime 2060691401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (10303457, 1)]) (.cons p2 (.cons p5 (.cons p10303457 .nil))) (by decide +kernel)
private theorem p4121382803 : Nat.Prime 4121382803 :=
  certified_prime (a:=2) (f:=[(2, 1), (2060691401, 1)]) (.cons p2 (.cons p2060691401 .nil)) (by decide +kernel)
private theorem p21157 : Nat.Prime 21157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4121383601 : Nat.Prime 4121383601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (487, 1), (21157, 1)]) (.cons p2 (.cons p5 (.cons p487 (.cons p21157 .nil)))) (by decide +kernel)
private theorem row16048 : Covered 16048 16049 :=
  one (certified_pair (j:=16048) (d:=399) p4121382803 p4121383601 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p13921 : Nat.Prime 13921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4121896733 : Nat.Prime 4121896733 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (937, 1), (13921, 1)]) (.cons p2 (.cons p79 (.cons p937 (.cons p13921 .nil)))) (by decide +kernel)
private theorem p110477 : Nat.Prime 110477 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (389, 1)]) (.cons p2 (.cons p71 (.cons p389 .nil))) (by decide +kernel)
private theorem p4121896871 : Nat.Prime 4121896871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (41, 1), (110477, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p41 (.cons p110477 .nil)))))) (by decide +kernel)
private theorem row16049 : Covered 16049 16050 :=
  one (certified_pair (j:=16049) (d:=69) p4121896733 p4121896871 (by decide +kernel))
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p31230379 : Nat.Prime 31230379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (653, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p2657 .nil)))) (by decide +kernel)
private theorem p4122410029 : Nat.Prime 4122410029 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (31230379, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31230379 .nil)))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p7550203 : Nat.Prime 7550203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (139, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p823 .nil))))) (by decide +kernel)
private theorem p4122410839 : Nat.Prime 4122410839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (7550203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p7550203 .nil))))) (by decide +kernel)
private theorem row16050 : Covered 16050 16051 :=
  one (certified_pair (j:=16050) (d:=405) p4122410029 p4122410839 (by decide +kernel))
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p76697 : Nat.Prime 76697 :=
  certified_prime (a:=3) (f:=[(2, 3), (9587, 1)]) (.cons p2 (.cons p9587 .nil)) (by decide +kernel)
private theorem p4122923933 : Nat.Prime 4122923933 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (151, 1), (76697, 1)]) (.cons p2 (.cons p89 (.cons p151 (.cons p76697 .nil)))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p527633 : Nat.Prime 527633 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (673, 1)]) (.cons p2 (.cons p7 (.cons p673 .nil))) (by decide +kernel)
private theorem p4122924263 : Nat.Prime 4122924263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3907, 1), (527633, 1)]) (.cons p2 (.cons p3907 (.cons p527633 .nil))) (by decide +kernel)
private theorem row16051 : Covered 16051 16052 :=
  one (certified_pair (j:=16051) (d:=165) p4122923933 p4122924263 (by decide +kernel))
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p604787 : Nat.Prime 604787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (3323, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3323 .nil)))) (by decide +kernel)
private theorem p4123437767 : Nat.Prime 4123437767 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (487, 1), (604787, 1)]) (.cons p2 (.cons p7 (.cons p487 (.cons p604787 .nil)))) (by decide +kernel)
private theorem p45613 : Nat.Prime 45613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p182453 : Nat.Prime 182453 :=
  certified_prime (a:=2) (f:=[(2, 2), (45613, 1)]) (.cons p2 (.cons p45613 .nil)) (by decide +kernel)
private theorem p206171891 : Nat.Prime 206171891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (113, 1), (182453, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p182453 .nil)))) (by decide +kernel)
private theorem p4123437821 : Nat.Prime 4123437821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (206171891, 1)]) (.cons p2 (.cons p5 (.cons p206171891 .nil))) (by decide +kernel)
private theorem row16052 : Covered 16052 16053 :=
  one (certified_pair (j:=16052) (d:=27) p4123437767 p4123437821 (by decide +kernel))
private theorem p3797377 : Nat.Prime 3797377 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (11, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p31 .nil))))) (by decide +kernel)
private theorem p4123951423 : Nat.Prime 4123951423 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (181, 1), (3797377, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p3797377 .nil)))) (by decide +kernel)
private theorem p541201 : Nat.Prime 541201 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p4123951621 : Nat.Prime 4123951621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (127, 1), (541201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p541201 .nil))))) (by decide +kernel)
private theorem row16053 : Covered 16053 16054 :=
  one (certified_pair (j:=16053) (d:=99) p4123951423 p4123951621 (by decide +kernel))
private theorem p10891 : Nat.Prime 10891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p23669 : Nat.Prime 23669 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (97, 1)]) (.cons p2 (.cons p61 (.cons p97 .nil))) (by decide +kernel)
private theorem p515558159 : Nat.Prime 515558159 :=
  certified_prime (a:=7) (f:=[(2, 1), (10891, 1), (23669, 1)]) (.cons p2 (.cons p10891 (.cons p23669 .nil))) (by decide +kernel)
private theorem p4124465273 : Nat.Prime 4124465273 :=
  certified_prime (a:=3) (f:=[(2, 3), (515558159, 1)]) (.cons p2 (.cons p515558159 .nil)) (by decide +kernel)
private theorem p33749 : Nat.Prime 33749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p4124465291 : Nat.Prime 4124465291 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (101, 1), (33749, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p101 (.cons p33749 .nil))))) (by decide +kernel)
private theorem row16054 : Covered 16054 16055 :=
  one (certified_pair (j:=16054) (d:=9) p4124465273 p4124465291 (by decide +kernel))
private theorem p16703 : Nat.Prime 16703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p701527 : Nat.Prime 701527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (16703, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16703 .nil)))) (by decide +kernel)
private theorem p147320671 : Nat.Prime 147320671 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (701527, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p701527 .nil))))) (by decide +kernel)
private theorem p4124978789 : Nat.Prime 4124978789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (147320671, 1)]) (.cons p2 (.cons p7 (.cons p147320671 .nil))) (by decide +kernel)
private theorem p2549431 : Nat.Prime 2549431 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2179 .nil))))) (by decide +kernel)
private theorem p4124979359 : Nat.Prime 4124979359 :=
  certified_prime (a:=7) (f:=[(2, 1), (809, 1), (2549431, 1)]) (.cons p2 (.cons p809 (.cons p2549431 .nil))) (by decide +kernel)
private theorem row16055 : Covered 16055 16056 :=
  one (certified_pair (j:=16055) (d:=285) p4124978789 p4124979359 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12823 : Nat.Prime 12823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p4125492499 : Nat.Prime 4125492499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (43, 2), (12823, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p12823 .nil))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p4125493297 : Nat.Prime 4125493297 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 4), (1423, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p1423 (.cons p2237 .nil)))) (by decide +kernel)
private theorem row16056 : Covered 16056 16057 :=
  one (certified_pair (j:=16056) (d:=399) p4125492499 p4125493297 (by decide +kernel))
private theorem p74779 : Nat.Prime 74779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p8524807 : Nat.Prime 8524807 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (74779, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p74779 .nil)))) (by decide +kernel)
private theorem p4126006589 : Nat.Prime 4126006589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (8524807, 1)]) (.cons p2 (.cons p11 (.cons p8524807 .nil))) (by decide +kernel)
private theorem p459671 : Nat.Prime 459671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p187545769 : Nat.Prime 187545769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (459671, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p459671 .nil)))) (by decide +kernel)
private theorem p4126006919 : Nat.Prime 4126006919 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (187545769, 1)]) (.cons p2 (.cons p11 (.cons p187545769 .nil))) (by decide +kernel)
private theorem row16057 : Covered 16057 16058 :=
  one (certified_pair (j:=16057) (d:=165) p4126006589 p4126006919 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p16063 : Nat.Prime 16063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p2677 .nil))) (by decide +kernel)
private theorem p64476883 : Nat.Prime 64476883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (223, 1), (16063, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p16063 .nil)))) (by decide +kernel)
private theorem p4126520513 : Nat.Prime 4126520513 :=
  certified_prime (a:=3) (f:=[(2, 6), (64476883, 1)]) (.cons p2 (.cons p64476883 .nil)) (by decide +kernel)
private theorem p69941 : Nat.Prime 69941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p3497051 : Nat.Prime 3497051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (69941, 1)]) (.cons p2 (.cons p5 (.cons p69941 .nil))) (by decide +kernel)
private theorem p6994103 : Nat.Prime 6994103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3497051, 1)]) (.cons p2 (.cons p3497051 .nil)) (by decide +kernel)
private theorem p4126520771 : Nat.Prime 4126520771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (6994103, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p6994103 .nil)))) (by decide +kernel)
private theorem row16058 : Covered 16058 16059 :=
  one (certified_pair (j:=16058) (d:=129) p4126520513 p4126520771 (by decide +kernel))
private theorem p4127034337 : Nat.Prime 4127034337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (227, 1), (229, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p229 (.cons p827 .nil))))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p50417 : Nat.Prime 50417 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (137, 1)]) (.cons p2 (.cons p23 (.cons p137 .nil))) (by decide +kernel)
private theorem p4127034787 : Nat.Prime 4127034787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1949, 1), (50417, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1949 (.cons p50417 .nil))))) (by decide +kernel)
private theorem row16059 : Covered 16059 16060 :=
  one (certified_pair (j:=16059) (d:=225) p4127034337 p4127034787 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4127547257 : Nat.Prime 4127547257 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (107, 1), (293, 1), (2351, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p293 (.cons p2351 .nil))))) (by decide +kernel)
private theorem p567751 : Nat.Prime 567751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p757 .nil)))) (by decide +kernel)
private theorem p4127549771 : Nat.Prime 4127549771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (727, 1), (567751, 1)]) (.cons p2 (.cons p5 (.cons p727 (.cons p567751 .nil)))) (by decide +kernel)
private theorem row16060 : Covered 16060 16061 :=
  one (certified_pair (j:=16060) (d:=1257) p4127547257 p4127549771 (by decide +kernel))
private theorem p4128062093 : Nat.Prime 4128062093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (43, 1), (53, 1), (5881, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p53 (.cons p5881 .nil)))))) (by decide +kernel)
private theorem p17957 : Nat.Prime 17957 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 2)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p4128062903 : Nat.Prime 4128062903 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (839, 1), (17957, 1)]) (.cons p2 (.cons p137 (.cons p839 (.cons p17957 .nil)))) (by decide +kernel)
private theorem row16061 : Covered 16061 16062 :=
  one (certified_pair (j:=16061) (d:=405) p4128062093 p4128062903 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p27479 : Nat.Prime 27479 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (1249, 1)]) (.cons p2 (.cons p11 (.cons p1249 .nil))) (by decide +kernel)
private theorem p54959 : Nat.Prime 54959 :=
  certified_prime (a:=7) (f:=[(2, 1), (27479, 1)]) (.cons p2 (.cons p27479 .nil)) (by decide +kernel)
private theorem p109919 : Nat.Prime 109919 :=
  certified_prime (a:=17) (f:=[(2, 1), (54959, 1)]) (.cons p2 (.cons p54959 .nil)) (by decide +kernel)
private theorem p219839 : Nat.Prime 219839 :=
  certified_prime (a:=7) (f:=[(2, 1), (109919, 1)]) (.cons p2 (.cons p109919 .nil)) (by decide +kernel)
private theorem p4128576421 : Nat.Prime 4128576421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (313, 1), (219839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p219839 .nil))))) (by decide +kernel)
private theorem p2978771 : Nat.Prime 2978771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (139, 1), (2143, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p2143 .nil)))) (by decide +kernel)
private theorem p4128576607 : Nat.Prime 4128576607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (2978771, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2978771 .nil))))) (by decide +kernel)
private theorem row16062 : Covered 16062 16063 :=
  one (certified_pair (j:=16062) (d:=93) p4128576421 p4128576607 (by decide +kernel))
private theorem p176261 : Nat.Prime 176261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1259, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p4129090187 : Nat.Prime 4129090187 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (53, 1), (176261, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p53 (.cons p176261 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p82529 : Nat.Prime 82529 :=
  certified_prime (a:=3) (f:=[(2, 5), (2579, 1)]) (.cons p2 (.cons p2579 .nil)) (by decide +kernel)
private theorem p516136367 : Nat.Prime 516136367 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (59, 1), (82529, 1)]) (.cons p2 (.cons p53 (.cons p59 (.cons p82529 .nil)))) (by decide +kernel)
private theorem p4129090937 : Nat.Prime 4129090937 :=
  certified_prime (a:=3) (f:=[(2, 3), (516136367, 1)]) (.cons p2 (.cons p516136367 .nil)) (by decide +kernel)
private theorem row16063 : Covered 16063 16064 :=
  one (certified_pair (j:=16063) (d:=375) p4129090187 p4129090937 (by decide +kernel))
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p4129604471 : Nat.Prime 4129604471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (4139, 1), (5869, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4139 (.cons p5869 .nil))))) (by decide +kernel)
private theorem p1032401203 : Nat.Prime 1032401203 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (461, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p461 (.cons p751 .nil)))))) (by decide +kernel)
private theorem p4129604813 : Nat.Prime 4129604813 :=
  certified_prime (a:=2) (f:=[(2, 2), (1032401203, 1)]) (.cons p2 (.cons p1032401203 .nil)) (by decide +kernel)
private theorem row16064 : Covered 16064 16065 :=
  one (certified_pair (j:=16064) (d:=171) p4129604471 p4129604813 (by decide +kernel))
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p10709 : Nat.Prime 10709 :=
  certified_prime (a:=2) (f:=[(2, 2), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p76483679 : Nat.Prime 76483679 :=
  certified_prime (a:=23) (f:=[(2, 1), (3571, 1), (10709, 1)]) (.cons p2 (.cons p3571 (.cons p10709 .nil))) (by decide +kernel)
private theorem p4130118667 : Nat.Prime 4130118667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (76483679, 1)]) (.cons p2 (.cons p3 (.cons p76483679 .nil))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p1110247 : Nat.Prime 1110247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (9739, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9739 .nil)))) (by decide +kernel)
private theorem p4130118841 : Nat.Prime 4130118841 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (1110247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1110247 .nil))))) (by decide +kernel)
private theorem row16065 : Covered 16065 16066 :=
  one (certified_pair (j:=16065) (d:=87) p4130118667 p4130118841 (by decide +kernel))
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p4130632007 : Nat.Prime 4130632007 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (1879, 1), (7001, 1)]) (.cons p2 (.cons p157 (.cons p1879 (.cons p7001 .nil)))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p4130633789 : Nat.Prime 4130633789 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (1951, 1), (8677, 1)]) (.cons p2 (.cons p61 (.cons p1951 (.cons p8677 .nil)))) (by decide +kernel)
private theorem row16066 : Covered 16066 16067 :=
  one (certified_pair (j:=16066) (d:=891) p4130632007 p4130633789 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p357737 : Nat.Prime 357737 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (461, 1)]) (.cons p2 (.cons p97 (.cons p461 .nil))) (by decide +kernel)
private theorem p2065573439 : Nat.Prime 2065573439 :=
  certified_prime (a:=13) (f:=[(2, 1), (2887, 1), (357737, 1)]) (.cons p2 (.cons p2887 (.cons p357737 .nil))) (by decide +kernel)
private theorem p4131146879 : Nat.Prime 4131146879 :=
  certified_prime (a:=13) (f:=[(2, 1), (2065573439, 1)]) (.cons p2 (.cons p2065573439 .nil)) (by decide +kernel)
private theorem p224129 : Nat.Prime 224129 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p2689549 : Nat.Prime 2689549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (224129, 1)]) (.cons p2 (.cons p3 (.cons p224129 .nil))) (by decide +kernel)
private theorem p1032786817 : Nat.Prime 1032786817 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (2689549, 1)]) (.cons p2 (.cons p3 (.cons p2689549 .nil))) (by decide +kernel)
private theorem p4131147269 : Nat.Prime 4131147269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1032786817, 1)]) (.cons p2 (.cons p1032786817 .nil)) (by decide +kernel)
private theorem row16067 : Covered 16067 16068 :=
  one (certified_pair (j:=16067) (d:=195) p4131146879 p4131147269 (by decide +kernel))
private theorem p4131661021 : Nat.Prime 4131661021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (43, 1), (139, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p43 (.cons p139 (.cons p281 .nil))))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p57881 : Nat.Prime 57881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p1447 .nil))) (by decide +kernel)
private theorem p4131661543 : Nat.Prime 4131661543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11897, 1), (57881, 1)]) (.cons p2 (.cons p3 (.cons p11897 (.cons p57881 .nil)))) (by decide +kernel)
private theorem row16068 : Covered 16068 16069 :=
  one (certified_pair (j:=16068) (d:=261) p4131661021 p4131661543 (by decide +kernel))
private theorem p9941 : Nat.Prime 9941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4132175471 : Nat.Prime 4132175471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (197, 1), (211, 1), (9941, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p211 (.cons p9941 .nil))))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p147577699 : Nat.Prime 147577699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2689, 1), (3049, 1)]) (.cons p2 (.cons p3 (.cons p2689 (.cons p3049 .nil)))) (by decide +kernel)
private theorem p4132175573 : Nat.Prime 4132175573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (147577699, 1)]) (.cons p2 (.cons p7 (.cons p147577699 .nil))) (by decide +kernel)
private theorem row16069 : Covered 16069 16070 :=
  one (certified_pair (j:=16069) (d:=51) p4132175471 p4132175573 (by decide +kernel))
private theorem p778871 : Nat.Prime 778871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (71, 1), (1097, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p4132689527 : Nat.Prime 4132689527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (379, 1), (778871, 1)]) (.cons p2 (.cons p7 (.cons p379 (.cons p778871 .nil)))) (by decide +kernel)
private theorem p64013 : Nat.Prime 64013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1231, 1)]) (.cons p2 (.cons p13 (.cons p1231 .nil))) (by decide +kernel)
private theorem p384079 : Nat.Prime 384079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (64013, 1)]) (.cons p2 (.cons p3 (.cons p64013 .nil))) (by decide +kernel)
private theorem p206634503 : Nat.Prime 206634503 :=
  certified_prime (a:=5) (f:=[(2, 1), (269, 1), (384079, 1)]) (.cons p2 (.cons p269 (.cons p384079 .nil))) (by decide +kernel)
private theorem p4132690061 : Nat.Prime 4132690061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (206634503, 1)]) (.cons p2 (.cons p5 (.cons p206634503 .nil))) (by decide +kernel)
private theorem row16070 : Covered 16070 16071 :=
  one (certified_pair (j:=16070) (d:=267) p4132689527 p4132690061 (by decide +kernel))
private theorem p4133203933 : Nat.Prime 4133203933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 2), (41, 1), (4519, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p41 (.cons p4519 .nil)))))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p4133204263 : Nat.Prime 4133204263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (4201, 1), (4969, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4201 (.cons p4969 .nil))))) (by decide +kernel)
private theorem row16071 : Covered 16071 16072 :=
  one (certified_pair (j:=16071) (d:=165) p4133203933 p4133204263 (by decide +kernel))
private theorem p465089 : Nat.Prime 465089 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 2), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p930179 : Nat.Prime 930179 :=
  certified_prime (a:=2) (f:=[(2, 1), (465089, 1)]) (.cons p2 (.cons p465089 .nil)) (by decide +kernel)
private theorem p1860359 : Nat.Prime 1860359 :=
  certified_prime (a:=7) (f:=[(2, 1), (930179, 1)]) (.cons p2 (.cons p930179 .nil)) (by decide +kernel)
private theorem p4133717699 : Nat.Prime 4133717699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (101, 1), (1860359, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p1860359 .nil)))) (by decide +kernel)
private theorem p529421 : Nat.Prime 529421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (103, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p257 .nil)))) (by decide +kernel)
private theorem p4133719169 : Nat.Prime 4133719169 :=
  certified_prime (a:=3) (f:=[(2, 7), (61, 1), (529421, 1)]) (.cons p2 (.cons p61 (.cons p529421 .nil))) (by decide +kernel)
private theorem row16072 : Covered 16072 16073 :=
  one (certified_pair (j:=16072) (d:=735) p4133717699 p4133719169 (by decide +kernel))
private theorem p9890509 : Nat.Prime 9890509 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (29, 1), (97, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 (.cons p293 .nil))))) (by decide +kernel)
private theorem p4134232763 : Nat.Prime 4134232763 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (9890509, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p9890509 .nil)))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p12809 : Nat.Prime 12809 :=
  certified_prime (a:=3) (f:=[(2, 3), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p4134232841 : Nat.Prime 4134232841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (8069, 1), (12809, 1)]) (.cons p2 (.cons p5 (.cons p8069 (.cons p12809 .nil)))) (by decide +kernel)
private theorem row16073 : Covered 16073 16074 :=
  one (certified_pair (j:=16073) (d:=39) p4134232763 p4134232841 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p59351 : Nat.Prime 59351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (1187, 1)]) (.cons p2 (.cons p5 (.cons p1187 .nil))) (by decide +kernel)
private theorem p4134746767 : Nat.Prime 4134746767 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (683, 1), (59351, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p683 (.cons p59351 .nil))))) (by decide +kernel)
private theorem p29173 : Nat.Prime 29173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p4134747637 : Nat.Prime 4134747637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (127, 1), (29173, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 (.cons p29173 .nil))))) (by decide +kernel)
private theorem row16074 : Covered 16074 16075 :=
  one (certified_pair (j:=16074) (d:=435) p4134746767 p4134747637 (by decide +kernel))
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p27239 : Nat.Prime 27239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13619, 1)]) (.cons p2 (.cons p13619 .nil)) (by decide +kernel)
private theorem p4135261547 : Nat.Prime 4135261547 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (5839, 1), (27239, 1)]) (.cons p2 (.cons p13 (.cons p5839 (.cons p27239 .nil)))) (by decide +kernel)
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p15733 : Nat.Prime 15733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4135261721 : Nat.Prime 4135261721 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (6571, 1), (15733, 1)]) (.cons p2 (.cons p5 (.cons p6571 (.cons p15733 .nil)))) (by decide +kernel)
private theorem row16075 : Covered 16075 16076 :=
  one (certified_pair (j:=16075) (d:=87) p4135261547 p4135261721 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8474951 : Nat.Prime 8474951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (19, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p811 .nil))))) (by decide +kernel)
private theorem p4135776089 : Nat.Prime 4135776089 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (8474951, 1)]) (.cons p2 (.cons p61 (.cons p8474951 .nil))) (by decide +kernel)
private theorem p16901 : Nat.Prime 16901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4135776107 : Nat.Prime 4135776107 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (227, 1), (16901, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p227 (.cons p16901 .nil))))) (by decide +kernel)
private theorem row16076 : Covered 16076 16077 :=
  one (certified_pair (j:=16076) (d:=9) p4135776089 p4135776107 (by decide +kernel))
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p145133 : Nat.Prime 145133 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2791, 1)]) (.cons p2 (.cons p13 (.cons p2791 .nil))) (by decide +kernel)
private theorem p137876351 : Nat.Prime 137876351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (19, 1), (145133, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p145133 .nil)))) (by decide +kernel)
private theorem p4136290531 : Nat.Prime 4136290531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (137876351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137876351 .nil)))) (by decide +kernel)
private theorem p43086361 : Nat.Prime 43086361 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (67, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p67 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p4136290657 : Nat.Prime 4136290657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43086361, 1)]) (.cons p2 (.cons p3 (.cons p43086361 .nil))) (by decide +kernel)
private theorem row16077 : Covered 16077 16078 :=
  one (certified_pair (j:=16077) (d:=63) p4136290531 p4136290657 (by decide +kernel))
private theorem p4136804927 : Nat.Prime 4136804927 :=
  certified_prime (a:=5) (f:=[(2, 1), (433, 1), (449, 1), (10639, 1)]) (.cons p2 (.cons p433 (.cons p449 (.cons p10639 .nil)))) (by decide +kernel)
private theorem p99223 : Nat.Prime 99223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p719 .nil)))) (by decide +kernel)
private theorem p4136805317 : Nat.Prime 4136805317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1489, 1), (99223, 1)]) (.cons p2 (.cons p7 (.cons p1489 (.cons p99223 .nil)))) (by decide +kernel)
private theorem row16078 : Covered 16078 16079 :=
  one (certified_pair (j:=16078) (d:=195) p4136804927 p4136805317 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p406177 : Nat.Prime 406177 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (4231, 1)]) (.cons p2 (.cons p3 (.cons p4231 .nil))) (by decide +kernel)
private theorem p4137318923 : Nat.Prime 4137318923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (463, 1), (406177, 1)]) (.cons p2 (.cons p11 (.cons p463 (.cons p406177 .nil)))) (by decide +kernel)
private theorem p9403001 : Nat.Prime 9403001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (9403, 1)]) (.cons p2 (.cons p5 (.cons p9403 .nil))) (by decide +kernel)
private theorem p4137320441 : Nat.Prime 4137320441 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (11, 1), (9403001, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p9403001 .nil)))) (by decide +kernel)
private theorem row16079 : Covered 16079 16080 :=
  one (certified_pair (j:=16079) (d:=759) p4137318923 p4137320441 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p137927791 : Nat.Prime 137927791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p1531 .nil))))))) (by decide +kernel)
private theorem p4137833731 : Nat.Prime 4137833731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (137927791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137927791 .nil)))) (by decide +kernel)
private theorem p422573 : Nat.Prime 422573 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (1187, 1)]) (.cons p2 (.cons p89 (.cons p1187 .nil))) (by decide +kernel)
private theorem p4137834817 : Nat.Prime 4137834817 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (17, 1), (422573, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p422573 .nil)))) (by decide +kernel)
private theorem row16080 : Covered 16080 16081 :=
  one (certified_pair (j:=16080) (d:=543) p4137833731 p4137834817 (by decide +kernel))
private theorem p749429 : Nat.Prime 749429 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (103, 1), (107, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4138346939 : Nat.Prime 4138346939 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (251, 1), (749429, 1)]) (.cons p2 (.cons p11 (.cons p251 (.cons p749429 .nil)))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p242747 : Nat.Prime 242747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (2477, 1)]) (.cons p2 (.cons p7 (.cons p2477 .nil))) (by decide +kernel)
private theorem p4138350857 : Nat.Prime 4138350857 :=
  certified_prime (a:=3) (f:=[(2, 3), (2131, 1), (242747, 1)]) (.cons p2 (.cons p2131 (.cons p242747 .nil))) (by decide +kernel)
private theorem row16081 : Covered 16081 16082 :=
  one (certified_pair (j:=16081) (d:=1959) p4138346939 p4138350857 (by decide +kernel))
private theorem p343531 : Nat.Prime 343531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p347 .nil))))) (by decide +kernel)
private theorem p2061187 : Nat.Prime 2061187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (343531, 1)]) (.cons p2 (.cons p3 (.cons p343531 .nil))) (by decide +kernel)
private theorem p4138863497 : Nat.Prime 4138863497 :=
  certified_prime (a:=3) (f:=[(2, 3), (251, 1), (2061187, 1)]) (.cons p2 (.cons p251 (.cons p2061187 .nil))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p10723 : Nat.Prime 10723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p1787 .nil))) (by decide +kernel)
private theorem p59126623 : Nat.Prime 59126623 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (919, 1), (10723, 1)]) (.cons p2 (.cons p3 (.cons p919 (.cons p10723 .nil)))) (by decide +kernel)
private theorem p4138863611 : Nat.Prime 4138863611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (59126623, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59126623 .nil)))) (by decide +kernel)
private theorem row16082 : Covered 16082 16083 :=
  one (certified_pair (j:=16082) (d:=57) p4138863497 p4138863611 (by decide +kernel))
private theorem p160441 : Nat.Prime 160441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p191 .nil))))) (by decide +kernel)
private theorem p68989631 : Nat.Prime 68989631 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (43, 1), (160441, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p160441 .nil)))) (by decide +kernel)
private theorem p4139377861 : Nat.Prime 4139377861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (68989631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p68989631 .nil)))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p179801 : Nat.Prime 179801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4139378623 : Nat.Prime 4139378623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1279, 1), (179801, 1)]) (.cons p2 (.cons p3 (.cons p1279 (.cons p179801 .nil)))) (by decide +kernel)
private theorem row16083 : Covered 16083 16084 :=
  one (certified_pair (j:=16083) (d:=381) p4139377861 p4139378623 (by decide +kernel))
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p72719 : Nat.Prime 72719 :=
  certified_prime (a:=11) (f:=[(2, 1), (103, 1), (353, 1)]) (.cons p2 (.cons p103 (.cons p353 .nil))) (by decide +kernel)
private theorem p4139892671 : Nat.Prime 4139892671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (5693, 1), (72719, 1)]) (.cons p2 (.cons p5 (.cons p5693 (.cons p72719 .nil)))) (by decide +kernel)
private theorem p9967 : Nat.Prime 9967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p47044241 : Nat.Prime 47044241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (59, 1), (9967, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p9967 .nil)))) (by decide +kernel)
private theorem p94088483 : Nat.Prime 94088483 :=
  certified_prime (a:=2) (f:=[(2, 1), (47044241, 1)]) (.cons p2 (.cons p47044241 .nil)) (by decide +kernel)
private theorem p4139893253 : Nat.Prime 4139893253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (94088483, 1)]) (.cons p2 (.cons p11 (.cons p94088483 .nil))) (by decide +kernel)
private theorem row16084 : Covered 16084 16085 :=
  one (certified_pair (j:=16084) (d:=291) p4139892671 p4139893253 (by decide +kernel))
private theorem p24551 : Nat.Prime 24551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (491, 1)]) (.cons p2 (.cons p5 (.cons p491 .nil))) (by decide +kernel)
private theorem p49103 : Nat.Prime 49103 :=
  certified_prime (a:=5) (f:=[(2, 1), (24551, 1)]) (.cons p2 (.cons p24551 .nil)) (by decide +kernel)
private theorem p98207 : Nat.Prime 98207 :=
  certified_prime (a:=5) (f:=[(2, 1), (49103, 1)]) (.cons p2 (.cons p49103 .nil)) (by decide +kernel)
private theorem p24355337 : Nat.Prime 24355337 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (98207, 1)]) (.cons p2 (.cons p31 (.cons p98207 .nil))) (by decide +kernel)
private theorem p4140407291 : Nat.Prime 4140407291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (24355337, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p24355337 .nil)))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p2221249 : Nat.Prime 2221249 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (23, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p503 .nil)))) (by decide +kernel)
private theorem p4140408137 : Nat.Prime 4140408137 :=
  certified_prime (a:=3) (f:=[(2, 3), (233, 1), (2221249, 1)]) (.cons p2 (.cons p233 (.cons p2221249 .nil))) (by decide +kernel)
private theorem row16085 : Covered 16085 16086 :=
  one (certified_pair (j:=16085) (d:=423) p4140407291 p4140408137 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p172538419 : Nat.Prime 172538419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (1039, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1039 (.cons p2129 .nil))))) (by decide +kernel)
private theorem p4140922057 : Nat.Prime 4140922057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (172538419, 1)]) (.cons p2 (.cons p3 (.cons p172538419 .nil))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p1036267 : Nat.Prime 1036267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2243 .nil))))) (by decide +kernel)
private theorem p690153823 : Nat.Prime 690153823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (1036267, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1036267 .nil)))) (by decide +kernel)
private theorem p4140922939 : Nat.Prime 4140922939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (690153823, 1)]) (.cons p2 (.cons p3 (.cons p690153823 .nil))) (by decide +kernel)
private theorem row16086 : Covered 16086 16087 :=
  one (certified_pair (j:=16086) (d:=441) p4140922057 p4140922939 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8629 : Nat.Prime 8629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p4141436777 : Nat.Prime 4141436777 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (3529, 1), (8629, 1)]) (.cons p2 (.cons p17 (.cons p3529 (.cons p8629 .nil)))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p7529887 : Nat.Prime 7529887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p4597 .nil))))) (by decide +kernel)
private theorem p4141437851 : Nat.Prime 4141437851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (7529887, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7529887 .nil)))) (by decide +kernel)
private theorem row16087 : Covered 16087 16088 :=
  one (certified_pair (j:=16087) (d:=537) p4141436777 p4141437851 (by decide +kernel))
private theorem p38923 : Nat.Prime 38923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p4141952123 : Nat.Prime 4141952123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (691, 1), (38923, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p691 (.cons p38923 .nil))))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11057 : Nat.Prime 11057 :=
  certified_prime (a:=3) (f:=[(2, 4), (691, 1)]) (.cons p2 (.cons p691 .nil)) (by decide +kernel)
private theorem p4141952201 : Nat.Prime 4141952201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1873, 1), (11057, 1)]) (.cons p2 (.cons p5 (.cons p1873 (.cons p11057 .nil)))) (by decide +kernel)
private theorem row16088 : Covered 16088 16089 :=
  one (certified_pair (j:=16088) (d:=39) p4141952123 p4141952201 (by decide +kernel))
private theorem p497773 : Nat.Prime 497773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p419 .nil)))) (by decide +kernel)
private theorem p4142466907 : Nat.Prime 4142466907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (73, 1), (497773, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p497773 .nil))))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10069 : Nat.Prime 10069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p839 .nil))) (by decide +kernel)
private theorem p172602799 : Nat.Prime 172602799 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (2857, 1), (10069, 1)]) (.cons p2 (.cons p3 (.cons p2857 (.cons p10069 .nil)))) (by decide +kernel)
private theorem p4142467177 : Nat.Prime 4142467177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (172602799, 1)]) (.cons p2 (.cons p3 (.cons p172602799 .nil))) (by decide +kernel)
private theorem row16089 : Covered 16089 16090 :=
  one (certified_pair (j:=16089) (d:=135) p4142466907 p4142467177 (by decide +kernel))
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p613957 : Nat.Prime 613957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (7309, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7309 .nil)))) (by decide +kernel)
private theorem p4142981837 : Nat.Prime 4142981837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (241, 1), (613957, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p613957 .nil)))) (by decide +kernel)
private theorem p414298207 : Nat.Prime 414298207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (43, 1), (71, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p71 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p4142982071 : Nat.Prime 4142982071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (414298207, 1)]) (.cons p2 (.cons p5 (.cons p414298207 .nil))) (by decide +kernel)
private theorem row16090 : Covered 16090 16091 :=
  one (certified_pair (j:=16090) (d:=117) p4142981837 p4142982071 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4143496457 : Nat.Prime 4143496457 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1), (937, 1), (1621, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p937 (.cons p1621 .nil))))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p241013 : Nat.Prime 241013 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (677, 1)]) (.cons p2 (.cons p89 (.cons p677 .nil))) (by decide +kernel)
private theorem p3374183 : Nat.Prime 3374183 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (241013, 1)]) (.cons p2 (.cons p7 (.cons p241013 .nil))) (by decide +kernel)
private theorem p6748367 : Nat.Prime 6748367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3374183, 1)]) (.cons p2 (.cons p3374183 .nil)) (by decide +kernel)
private theorem p4143497339 : Nat.Prime 4143497339 :=
  certified_prime (a:=2) (f:=[(2, 1), (307, 1), (6748367, 1)]) (.cons p2 (.cons p307 (.cons p6748367 .nil))) (by decide +kernel)
private theorem row16091 : Covered 16091 16092 :=
  one (certified_pair (j:=16091) (d:=441) p4143496457 p4143497339 (by decide +kernel))
private theorem p338563 : Nat.Prime 338563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2687 .nil)))) (by decide +kernel)
private theorem p4144011121 : Nat.Prime 4144011121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (17, 1), (338563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p338563 .nil))))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p4144012627 : Nat.Prime 4144012627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (263, 1), (8783, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p263 (.cons p8783 .nil)))))) (by decide +kernel)
private theorem row16092 : Covered 16092 16093 :=
  one (certified_pair (j:=16092) (d:=753) p4144011121 p4144012627 (by decide +kernel))
private theorem p11113 : Nat.Prime 11113 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p94193789 : Nat.Prime 94193789 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (163, 1), (11113, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p11113 .nil)))) (by decide +kernel)
private theorem p4144526717 : Nat.Prime 4144526717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (94193789, 1)]) (.cons p2 (.cons p11 (.cons p94193789 .nil))) (by decide +kernel)
private theorem p1308247 : Nat.Prime 1308247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 (.cons p83 .nil))))) (by decide +kernel)
private theorem p7849483 : Nat.Prime 7849483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1308247, 1)]) (.cons p2 (.cons p3 (.cons p1308247 .nil))) (by decide +kernel)
private theorem p188387593 : Nat.Prime 188387593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7849483, 1)]) (.cons p2 (.cons p3 (.cons p7849483 .nil))) (by decide +kernel)
private theorem p4144527047 : Nat.Prime 4144527047 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (188387593, 1)]) (.cons p2 (.cons p11 (.cons p188387593 .nil))) (by decide +kernel)
private theorem row16093 : Covered 16093 16094 :=
  one (certified_pair (j:=16093) (d:=165) p4144526717 p4144527047 (by decide +kernel))
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4145041781 : Nat.Prime 4145041781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (41, 1), (157, 1), (2927, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p157 (.cons p2927 .nil)))))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p75703 : Nat.Prime 75703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p37 .nil))))) (by decide +kernel)
private theorem p4145042063 : Nat.Prime 4145042063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3911, 1), (75703, 1)]) (.cons p2 (.cons p7 (.cons p3911 (.cons p75703 .nil)))) (by decide +kernel)
private theorem row16094 : Covered 16094 16095 :=
  one (certified_pair (j:=16094) (d:=141) p4145041781 p4145042063 (by decide +kernel))
private theorem p41887 : Nat.Prime 41887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p4145556391 : Nat.Prime 4145556391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3299, 1), (41887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3299 (.cons p41887 .nil))))) (by decide +kernel)
private theorem p4145557597 : Nat.Prime 4145557597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (1423, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1423 (.cons p2357 .nil))))) (by decide +kernel)
private theorem row16095 : Covered 16095 16096 :=
  one (certified_pair (j:=16095) (d:=603) p4145556391 p4145557597 (by decide +kernel))
private theorem p14251 : Nat.Prime 14251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p72733 : Nat.Prime 72733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p4146071933 : Nat.Prime 4146071933 :=
  certified_prime (a:=2) (f:=[(2, 2), (14251, 1), (72733, 1)]) (.cons p2 (.cons p14251 (.cons p72733 .nil))) (by decide +kernel)
private theorem p1864241 : Nat.Prime 1864241 :=
  certified_prime (a:=13) (f:=[(2, 4), (5, 1), (7, 1), (3329, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3329 .nil)))) (by decide +kernel)
private theorem p14913929 : Nat.Prime 14913929 :=
  certified_prime (a:=3) (f:=[(2, 3), (1864241, 1)]) (.cons p2 (.cons p1864241 .nil)) (by decide +kernel)
private theorem p4146072263 : Nat.Prime 4146072263 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (14913929, 1)]) (.cons p2 (.cons p139 (.cons p14913929 .nil))) (by decide +kernel)
private theorem row16096 : Covered 16096 16097 :=
  one (certified_pair (j:=16096) (d:=165) p4146071933 p4146072263 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p71419 : Nat.Prime 71419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11903, 1)]) (.cons p2 (.cons p3 (.cons p11903 .nil))) (by decide +kernel)
private theorem p4146587141 : Nat.Prime 4146587141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2903, 1), (71419, 1)]) (.cons p2 (.cons p5 (.cons p2903 (.cons p71419 .nil)))) (by decide +kernel)
private theorem p664091 : Nat.Prime 664091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (53, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p179 .nil))))) (by decide +kernel)
private theorem p1328183 : Nat.Prime 1328183 :=
  certified_prime (a:=5) (f:=[(2, 1), (664091, 1)]) (.cons p2 (.cons p664091 .nil)) (by decide +kernel)
private theorem p4146587327 : Nat.Prime 4146587327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (223, 1), (1328183, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p1328183 .nil)))) (by decide +kernel)
private theorem row16097 : Covered 16097 16098 :=
  one (certified_pair (j:=16097) (d:=93) p4146587141 p4146587327 (by decide +kernel))
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4147102291 : Nat.Prime 4147102291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (199, 1), (6373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p199 (.cons p6373 .nil)))))) (by decide +kernel)
private theorem p4114189 : Nat.Prime 4114189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (59, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p149 .nil))))) (by decide +kernel)
private theorem p4147102513 : Nat.Prime 4147102513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (4114189, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4114189 .nil)))) (by decide +kernel)
private theorem row16098 : Covered 16098 16099 :=
  one (certified_pair (j:=16098) (d:=111) p4147102291 p4147102513 (by decide +kernel))
private theorem p99083 : Nat.Prime 99083 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (463, 1)]) (.cons p2 (.cons p107 (.cons p463 .nil))) (by decide +kernel)
private theorem p1387163 : Nat.Prime 1387163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (99083, 1)]) (.cons p2 (.cons p7 (.cons p99083 .nil))) (by decide +kernel)
private theorem p4147617371 : Nat.Prime 4147617371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (1387163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p1387163 .nil))))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p46183 : Nat.Prime 46183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p179 .nil)))) (by decide +kernel)
private theorem p277099 : Nat.Prime 277099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (46183, 1)]) (.cons p2 (.cons p3 (.cons p46183 .nil))) (by decide +kernel)
private theorem p4147617833 : Nat.Prime 4147617833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1871, 1), (277099, 1)]) (.cons p2 (.cons p1871 (.cons p277099 .nil))) (by decide +kernel)
private theorem row16099 : Covered 16099 16100 :=
  one (certified_pair (j:=16099) (d:=231) p4147617371 p4147617833 (by decide +kernel))
private theorem p362599 : Nat.Prime 362599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (223, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p271 .nil)))) (by decide +kernel)
private theorem p4148132561 : Nat.Prime 4148132561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (13, 1), (362599, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p362599 .nil))))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p4148133107 : Nat.Prime 4148133107 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (79, 1), (397, 1), (5087, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p397 (.cons p5087 .nil))))) (by decide +kernel)
private theorem row16100 : Covered 16100 16101 :=
  one (certified_pair (j:=16100) (d:=273) p4148132561 p4148133107 (by decide +kernel))
private theorem p2810737 : Nat.Prime 2810737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (131, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p149 .nil)))) (by decide +kernel)
private theorem p16864423 : Nat.Prime 16864423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2810737, 1)]) (.cons p2 (.cons p3 (.cons p2810737 .nil))) (by decide +kernel)
private theorem p4148648059 : Nat.Prime 4148648059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (16864423, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p16864423 .nil)))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p647417 : Nat.Prime 647417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p4148648137 : Nat.Prime 4148648137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (89, 1), (647417, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p647417 .nil)))) (by decide +kernel)
private theorem row16101 : Covered 16101 16102 :=
  one (certified_pair (j:=16101) (d:=39) p4148648059 p4148648137 (by decide +kernel))
private theorem p17433457 : Nat.Prime 17433457 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (251, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p4149162767 : Nat.Prime 4149162767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (17433457, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p17433457 .nil)))) (by decide +kernel)
private theorem p234947 : Nat.Prime 234947 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (1487, 1)]) (.cons p2 (.cons p79 (.cons p1487 .nil))) (by decide +kernel)
private theorem p4149164021 : Nat.Prime 4149164021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (883, 1), (234947, 1)]) (.cons p2 (.cons p5 (.cons p883 (.cons p234947 .nil)))) (by decide +kernel)
private theorem row16102 : Covered 16102 16103 :=
  one (certified_pair (j:=16102) (d:=627) p4149162767 p4149164021 (by decide +kernel))
private theorem p16361 : Nat.Prime 16361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p785329 : Nat.Prime 785329 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (16361, 1)]) (.cons p2 (.cons p3 (.cons p16361 .nil))) (by decide +kernel)
private theorem p4149678437 : Nat.Prime 4149678437 :=
  certified_prime (a:=2) (f:=[(2, 2), (1321, 1), (785329, 1)]) (.cons p2 (.cons p1321 (.cons p785329 .nil))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p92507 : Nat.Prime 92507 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (2011, 1)]) (.cons p2 (.cons p23 (.cons p2011 .nil))) (by decide +kernel)
private theorem p4149679007 : Nat.Prime 4149679007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2039, 1), (92507, 1)]) (.cons p2 (.cons p11 (.cons p2039 (.cons p92507 .nil)))) (by decide +kernel)
private theorem row16103 : Covered 16103 16104 :=
  one (certified_pair (j:=16103) (d:=285) p4149678437 p4149679007 (by decide +kernel))
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p74843 : Nat.Prime 74843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1627, 1)]) (.cons p2 (.cons p23 (.cons p1627 .nil))) (by decide +kernel)
private theorem p691699007 : Nat.Prime 691699007 :=
  certified_prime (a:=5) (f:=[(2, 1), (4621, 1), (74843, 1)]) (.cons p2 (.cons p4621 (.cons p74843 .nil))) (by decide +kernel)
private theorem p4150194043 : Nat.Prime 4150194043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (691699007, 1)]) (.cons p2 (.cons p3 (.cons p691699007 .nil))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p11528317 : Nat.Prime 11528317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (179, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p1789 .nil)))) (by decide +kernel)
private theorem p4150194121 : Nat.Prime 4150194121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (11528317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11528317 .nil)))) (by decide +kernel)
private theorem row16104 : Covered 16104 16105 :=
  one (certified_pair (j:=16104) (d:=39) p4150194043 p4150194121 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p9973 : Nat.Prime 9973 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p159569 : Nat.Prime 159569 :=
  certified_prime (a:=3) (f:=[(2, 4), (9973, 1)]) (.cons p2 (.cons p9973 .nil)) (by decide +kernel)
private theorem p4150708829 : Nat.Prime 4150708829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (929, 1), (159569, 1)]) (.cons p2 (.cons p7 (.cons p929 (.cons p159569 .nil)))) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p336253 : Nat.Prime 336253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4003 .nil)))) (by decide +kernel)
private theorem p1345013 : Nat.Prime 1345013 :=
  certified_prime (a:=2) (f:=[(2, 2), (336253, 1)]) (.cons p2 (.cons p336253 .nil)) (by decide +kernel)
private theorem p4150710119 : Nat.Prime 4150710119 :=
  certified_prime (a:=19) (f:=[(2, 1), (1543, 1), (1345013, 1)]) (.cons p2 (.cons p1543 (.cons p1345013 .nil))) (by decide +kernel)
private theorem row16105 : Covered 16105 16106 :=
  one (certified_pair (j:=16105) (d:=645) p4150708829 p4150710119 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4151224877 : Nat.Prime 4151224877 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (3361, 1), (4349, 1)]) (.cons p2 (.cons p71 (.cons p3361 (.cons p4349 .nil)))) (by decide +kernel)
private theorem p410687 : Nat.Prime 410687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (47, 1), (257, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p257 .nil)))) (by decide +kernel)
private theorem p5749619 : Nat.Prime 5749619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (410687, 1)]) (.cons p2 (.cons p7 (.cons p410687 .nil))) (by decide +kernel)
private theorem p4151224919 : Nat.Prime 4151224919 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 2), (5749619, 1)]) (.cons p2 (.cons p19 (.cons p5749619 .nil))) (by decide +kernel)
private theorem row16106 : Covered 16106 16107 :=
  one (certified_pair (j:=16106) (d:=21) p4151224877 p4151224919 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p22013 : Nat.Prime 22013 :=
  certified_prime (a:=2) (f:=[(2, 2), (5503, 1)]) (.cons p2 (.cons p5503 .nil)) (by decide +kernel)
private theorem p22321183 : Nat.Prime 22321183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (22013, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p22013 .nil)))) (by decide +kernel)
private theorem p4151740039 : Nat.Prime 4151740039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (22321183, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p22321183 .nil)))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p71899 : Nat.Prime 71899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p521 .nil)))) (by decide +kernel)
private theorem p862789 : Nat.Prime 862789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71899, 1)]) (.cons p2 (.cons p3 (.cons p71899 .nil))) (by decide +kernel)
private theorem p4151740669 : Nat.Prime 4151740669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1), (862789, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p862789 .nil)))) (by decide +kernel)
private theorem row16107 : Covered 16107 16108 :=
  one (certified_pair (j:=16107) (d:=315) p4151740039 p4151740669 (by decide +kernel))
private theorem p14318123 : Nat.Prime 14318123 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (151, 1), (521, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p151 (.cons p521 .nil))))) (by decide +kernel)
private theorem p4152255671 : Nat.Prime 4152255671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (14318123, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p14318123 .nil)))) (by decide +kernel)
private theorem p173010667 : Nat.Prime 173010667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (47, 1), (151, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p151 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p1038064003 : Nat.Prime 1038064003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173010667, 1)]) (.cons p2 (.cons p3 (.cons p173010667 .nil))) (by decide +kernel)
private theorem p4152256013 : Nat.Prime 4152256013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1038064003, 1)]) (.cons p2 (.cons p1038064003 .nil)) (by decide +kernel)
private theorem row16108 : Covered 16108 16109 :=
  one (certified_pair (j:=16108) (d:=171) p4152255671 p4152256013 (by decide +kernel))
private theorem p299191 : Nat.Prime 299191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (9973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9973 .nil)))) (by decide +kernel)
private theorem p2076385541 : Nat.Prime 2076385541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (347, 1), (299191, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p299191 .nil)))) (by decide +kernel)
private theorem p4152771083 : Nat.Prime 4152771083 :=
  certified_prime (a:=2) (f:=[(2, 1), (2076385541, 1)]) (.cons p2 (.cons p2076385541 .nil)) (by decide +kernel)
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1759649 : Nat.Prime 1759649 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (4999, 1)]) (.cons p2 (.cons p11 (.cons p4999 .nil))) (by decide +kernel)
private theorem p4152771641 : Nat.Prime 4152771641 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (59, 1), (1759649, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1759649 .nil)))) (by decide +kernel)
private theorem row16109 : Covered 16109 16110 :=
  one (certified_pair (j:=16109) (d:=279) p4152771083 p4152771641 (by decide +kernel))
private theorem p994561 : Nat.Prime 994561 :=
  certified_prime (a:=17) (f:=[(2, 8), (3, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p4153286737 : Nat.Prime 4153286737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1), (994561, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p994561 .nil)))) (by decide +kernel)
private theorem p4153287091 : Nat.Prime 4153287091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (149, 1), (421, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p421 (.cons p2207 .nil)))))) (by decide +kernel)
private theorem row16110 : Covered 16110 16111 :=
  one (certified_pair (j:=16110) (d:=177) p4153286737 p4153287091 (by decide +kernel))
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p857161 : Nat.Prime 857161 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p4153802207 : Nat.Prime 4153802207 :=
  certified_prime (a:=5) (f:=[(2, 1), (2423, 1), (857161, 1)]) (.cons p2 (.cons p2423 (.cons p857161 .nil))) (by decide +kernel)
private theorem p2272321 : Nat.Prime 2272321 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 3), (5, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p4153802789 : Nat.Prime 4153802789 :=
  certified_prime (a:=2) (f:=[(2, 2), (457, 1), (2272321, 1)]) (.cons p2 (.cons p457 (.cons p2272321 .nil))) (by decide +kernel)
private theorem row16111 : Covered 16111 16112 :=
  one (certified_pair (j:=16111) (d:=291) p4153802207 p4153802789 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p5568791 : Nat.Prime 5568791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (157, 1), (3547, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p3547 .nil)))) (by decide +kernel)
private theorem p4154318087 : Nat.Prime 4154318087 :=
  certified_prime (a:=5) (f:=[(2, 1), (373, 1), (5568791, 1)]) (.cons p2 (.cons p373 (.cons p5568791 .nil))) (by decide +kernel)
private theorem p42391 : Nat.Prime 42391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p29673701 : Nat.Prime 29673701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (42391, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p42391 .nil)))) (by decide +kernel)
private theorem p4154318141 : Nat.Prime 4154318141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (29673701, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29673701 .nil)))) (by decide +kernel)
private theorem row16112 : Covered 16112 16113 :=
  one (certified_pair (j:=16112) (d:=27) p4154318087 p4154318141 (by decide +kernel))
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4154833411 : Nat.Prime 4154833411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (317, 1), (4801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p317 (.cons p4801 .nil))))))) (by decide +kernel)
private theorem p13757 : Nat.Prime 13757 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (181, 1)]) (.cons p2 (.cons p19 (.cons p181 .nil))) (by decide +kernel)
private theorem p4154834113 : Nat.Prime 4154834113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 2), (13, 1), (13757, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p13757 .nil))))) (by decide +kernel)
private theorem row16113 : Covered 16113 16114 :=
  one (certified_pair (j:=16113) (d:=351) p4154833411 p4154834113 (by decide +kernel))
private theorem p106739 : Nat.Prime 106739 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (643, 1)]) (.cons p2 (.cons p83 (.cons p643 .nil))) (by decide +kernel)
private theorem p4155349271 : Nat.Prime 4155349271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (229, 1), (106739, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p229 (.cons p106739 .nil))))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p4155349613 : Nat.Prime 4155349613 :=
  certified_prime (a:=2) (f:=[(2, 2), (607, 1), (857, 1), (1997, 1)]) (.cons p2 (.cons p607 (.cons p857 (.cons p1997 .nil)))) (by decide +kernel)
private theorem row16114 : Covered 16114 16115 :=
  one (certified_pair (j:=16114) (d:=171) p4155349271 p4155349613 (by decide +kernel))
private theorem p42743 : Nat.Prime 42743 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p71 .nil)))) (by decide +kernel)
private theorem p85487 : Nat.Prime 85487 :=
  certified_prime (a:=5) (f:=[(2, 1), (42743, 1)]) (.cons p2 (.cons p42743 .nil)) (by decide +kernel)
private theorem p4155865019 : Nat.Prime 4155865019 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (223, 1), (85487, 1)]) (.cons p2 (.cons p109 (.cons p223 (.cons p85487 .nil)))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p39227 : Nat.Prime 39227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1783, 1)]) (.cons p2 (.cons p11 (.cons p1783 .nil))) (by decide +kernel)
private theorem p4155865289 : Nat.Prime 4155865289 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (41, 1), (39227, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p41 (.cons p39227 .nil))))) (by decide +kernel)
private theorem row16115 : Covered 16115 16116 :=
  one (certified_pair (j:=16115) (d:=135) p4155865019 p4155865289 (by decide +kernel))
private theorem p4156380883 : Nat.Prime 4156380883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (439, 1), (593, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p593 (.cons p887 .nil))))) (by decide +kernel)
private theorem p21187 : Nat.Prime 21187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4156380913 : Nat.Prime 4156380913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (61, 1), (67, 1), (21187, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p67 (.cons p21187 .nil))))) (by decide +kernel)
private theorem row16116 : Covered 16116 16117 :=
  one (certified_pair (j:=16116) (d:=15) p4156380883 p4156380913 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p9404743 : Nat.Prime 9404743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (367, 1), (4271, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p4271 .nil)))) (by decide +kernel)
private theorem p4156896407 : Nat.Prime 4156896407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (9404743, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p9404743 .nil)))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p4156896941 : Nat.Prime 4156896941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (2287, 1), (12983, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2287 (.cons p12983 .nil))))) (by decide +kernel)
private theorem row16117 : Covered 16117 16118 :=
  one (certified_pair (j:=16117) (d:=267) p4156896407 p4156896941 (by decide +kernel))
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p31151 : Nat.Prime 31151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4157412461 : Nat.Prime 4157412461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6673, 1), (31151, 1)]) (.cons p2 (.cons p5 (.cons p6673 (.cons p31151 .nil)))) (by decide +kernel)
private theorem p2078706251 : Nat.Prime 2078706251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 5), (37, 1), (89, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p89 (.cons p101 .nil))))) (by decide +kernel)
private theorem p4157412503 : Nat.Prime 4157412503 :=
  certified_prime (a:=5) (f:=[(2, 1), (2078706251, 1)]) (.cons p2 (.cons p2078706251 .nil)) (by decide +kernel)
private theorem row16118 : Covered 16118 16119 :=
  one (certified_pair (j:=16118) (d:=21) p4157412461 p4157412503 (by decide +kernel))
private theorem p4157927887 : Nat.Prime 4157927887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (59, 1), (113, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p59 (.cons p113 (.cons p479 .nil))))))) (by decide +kernel)
private theorem p115498021 : Nat.Prime 115498021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (103, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p1699 .nil)))))) (by decide +kernel)
private theorem p4157928757 : Nat.Prime 4157928757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (115498021, 1)]) (.cons p2 (.cons p3 (.cons p115498021 .nil))) (by decide +kernel)
private theorem row16119 : Covered 16119 16120 :=
  one (certified_pair (j:=16119) (d:=435) p4157927887 p4157928757 (by decide +kernel))
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p95233 : Nat.Prime 95233 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p4158444179 : Nat.Prime 4158444179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3119, 1), (95233, 1)]) (.cons p2 (.cons p7 (.cons p3119 (.cons p95233 .nil)))) (by decide +kernel)
private theorem p4158444209 : Nat.Prime 4158444209 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (1069, 1), (6571, 1)]) (.cons p2 (.cons p37 (.cons p1069 (.cons p6571 .nil)))) (by decide +kernel)
private theorem row16120 : Covered 16120 16121 :=
  one (certified_pair (j:=16120) (d:=15) p4158444179 p4158444209 (by decide +kernel))
private theorem p3976061 : Nat.Prime 3976061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (31, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4158959807 : Nat.Prime 4158959807 :=
  certified_prime (a:=5) (f:=[(2, 1), (523, 1), (3976061, 1)]) (.cons p2 (.cons p523 (.cons p3976061 .nil))) (by decide +kernel)
private theorem p55897 : Nat.Prime 55897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 .nil)))) (by decide +kernel)
private theorem p4158960389 : Nat.Prime 4158960389 :=
  certified_prime (a:=7) (f:=[(2, 2), (11, 1), (19, 1), (89, 1), (55897, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p89 (.cons p55897 .nil))))) (by decide +kernel)
private theorem row16121 : Covered 16121 16122 :=
  one (certified_pair (j:=16121) (d:=291) p4158959807 p4158960389 (by decide +kernel))
private theorem p44879 : Nat.Prime 44879 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (1181, 1)]) (.cons p2 (.cons p19 (.cons p1181 .nil))) (by decide +kernel)
private theorem p4159475479 : Nat.Prime 4159475479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (271, 1), (44879, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p271 (.cons p44879 .nil))))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p28019 : Nat.Prime 28019 :=
  certified_prime (a:=2) (f:=[(2, 1), (14009, 1)]) (.cons p2 (.cons p14009 .nil)) (by decide +kernel)
private theorem p4159476589 : Nat.Prime 4159476589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (139, 1), (28019, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p139 (.cons p28019 .nil))))) (by decide +kernel)
private theorem row16122 : Covered 16122 16123 :=
  one (certified_pair (j:=16122) (d:=555) p4159475479 p4159476589 (by decide +kernel))
private theorem p128189 : Nat.Prime 128189 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (439, 1)]) (.cons p2 (.cons p73 (.cons p439 .nil))) (by decide +kernel)
private theorem p1794647 : Nat.Prime 1794647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (128189, 1)]) (.cons p2 (.cons p7 (.cons p128189 .nil))) (by decide +kernel)
private theorem p4159991747 : Nat.Prime 4159991747 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (61, 1), (1794647, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p1794647 .nil)))) (by decide +kernel)
private theorem p9285697 : Nat.Prime 9285697 :=
  certified_prime (a:=20) (f:=[(2, 6), (3, 2), (7, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4159992257 : Nat.Prime 4159992257 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (9285697, 1)]) (.cons p2 (.cons p7 (.cons p9285697 .nil))) (by decide +kernel)
private theorem row16123 : Covered 16123 16124 :=
  one (certified_pair (j:=16123) (d:=255) p4159991747 p4159992257 (by decide +kernel))
private theorem p4160507711 : Nat.Prime 4160507711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (19, 1), (67, 1), (317, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 (.cons p317 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p11161 : Nat.Prime 11161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4160508293 : Nat.Prime 4160508293 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (2273, 1), (11161, 1)]) (.cons p2 (.cons p41 (.cons p2273 (.cons p11161 .nil)))) (by decide +kernel)
private theorem row16124 : Covered 16124 16125 :=
  one (certified_pair (j:=16124) (d:=291) p4160507711 p4160508293 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p28319 : Nat.Prime 28319 :=
  certified_prime (a:=7) (f:=[(2, 1), (14159, 1)]) (.cons p2 (.cons p14159 .nil)) (by decide +kernel)
private theorem p4161023947 : Nat.Prime 4161023947 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (907, 1), (28319, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p28319 .nil)))) (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p35419 : Nat.Prime 35419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5903, 1)]) (.cons p2 (.cons p3 (.cons p5903 .nil))) (by decide +kernel)
private theorem p4161024121 : Nat.Prime 4161024121 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (89, 1), (35419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p89 (.cons p35419 .nil)))))) (by decide +kernel)
private theorem row16125 : Covered 16125 16126 :=
  one (certified_pair (j:=16125) (d:=87) p4161023947 p4161024121 (by decide +kernel))
private theorem p14251849 : Nat.Prime 14251849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p4161539909 : Nat.Prime 4161539909 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (14251849, 1)]) (.cons p2 (.cons p73 (.cons p14251849 .nil))) (by decide +kernel)
private theorem p27751 : Nat.Prime 27751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12765461 : Nat.Prime 12765461 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (23, 1), (27751, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p27751 .nil)))) (by decide +kernel)
private theorem p4161540287 : Nat.Prime 4161540287 :=
  certified_prime (a:=5) (f:=[(2, 1), (163, 1), (12765461, 1)]) (.cons p2 (.cons p163 (.cons p12765461 .nil))) (by decide +kernel)
private theorem row16126 : Covered 16126 16127 :=
  one (certified_pair (j:=16126) (d:=189) p4161539909 p4161540287 (by decide +kernel))
private theorem p22549 : Nat.Prime 22549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p1879 .nil))) (by decide +kernel)
private theorem p90197 : Nat.Prime 90197 :=
  certified_prime (a:=2) (f:=[(2, 2), (22549, 1)]) (.cons p2 (.cons p22549 .nil)) (by decide +kernel)
private theorem p721577 : Nat.Prime 721577 :=
  certified_prime (a:=3) (f:=[(2, 3), (90197, 1)]) (.cons p2 (.cons p90197 .nil)) (by decide +kernel)
private theorem p4162056137 : Nat.Prime 4162056137 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (103, 1), (721577, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p721577 .nil)))) (by decide +kernel)
private theorem p30269 : Nat.Prime 30269 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p60539 : Nat.Prime 60539 :=
  certified_prime (a:=2) (f:=[(2, 1), (30269, 1)]) (.cons p2 (.cons p30269 .nil)) (by decide +kernel)
private theorem p4162056251 : Nat.Prime 4162056251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 5), (11, 1), (60539, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p60539 .nil)))) (by decide +kernel)
private theorem row16127 : Covered 16127 16128 :=
  one (certified_pair (j:=16127) (d:=57) p4162056137 p4162056251 (by decide +kernel))
private theorem p102871 : Nat.Prime 102871 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p346881013 : Nat.Prime 346881013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (281, 1), (102871, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p102871 .nil)))) (by decide +kernel)
private theorem p4162572157 : Nat.Prime 4162572157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (346881013, 1)]) (.cons p2 (.cons p3 (.cons p346881013 .nil))) (by decide +kernel)
private theorem p242659 : Nat.Prime 242659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p61 .nil))))) (by decide +kernel)
private theorem p4162572487 : Nat.Prime 4162572487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (953, 1), (242659, 1)]) (.cons p2 (.cons p3 (.cons p953 (.cons p242659 .nil)))) (by decide +kernel)
private theorem row16128 : Covered 16128 16129 :=
  one (certified_pair (j:=16128) (d:=165) p4162572157 p4162572487 (by decide +kernel))
private theorem p310771 : Nat.Prime 310771 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p4163088317 : Nat.Prime 4163088317 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (197, 1), (310771, 1)]) (.cons p2 (.cons p17 (.cons p197 (.cons p310771 .nil)))) (by decide +kernel)
private theorem p2081544323 : Nat.Prime 2081544323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (2521, 1), (2887, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p2521 (.cons p2887 .nil))))) (by decide +kernel)
private theorem p4163088647 : Nat.Prime 4163088647 :=
  certified_prime (a:=5) (f:=[(2, 1), (2081544323, 1)]) (.cons p2 (.cons p2081544323 .nil)) (by decide +kernel)
private theorem row16129 : Covered 16129 16130 :=
  one (certified_pair (j:=16129) (d:=165) p4163088317 p4163088647 (by decide +kernel))
private theorem p353627 : Nat.Prime 353627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p67 .nil))))) (by decide +kernel)
private theorem p4163604299 : Nat.Prime 4163604299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 2), (353627, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p353627 .nil)))) (by decide +kernel)
private theorem p121487 : Nat.Prime 121487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1700819 : Nat.Prime 1700819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (121487, 1)]) (.cons p2 (.cons p7 (.cons p121487 .nil))) (by decide +kernel)
private theorem p30614743 : Nat.Prime 30614743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1700819, 1)]) (.cons p2 (.cons p3 (.cons p1700819 .nil))) (by decide +kernel)
private theorem p4163605049 : Nat.Prime 4163605049 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (30614743, 1)]) (.cons p2 (.cons p17 (.cons p30614743 .nil))) (by decide +kernel)
private theorem row16130 : Covered 16130 16131 :=
  one (certified_pair (j:=16130) (d:=375) p4163604299 p4163605049 (by decide +kernel))
private theorem p231340027 : Nat.Prime 231340027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (647, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p647 (.cons p2591 .nil))))) (by decide +kernel)
private theorem p4164120487 : Nat.Prime 4164120487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (231340027, 1)]) (.cons p2 (.cons p3 (.cons p231340027 .nil))) (by decide +kernel)
private theorem p347010109 : Nat.Prime 347010109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (577, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p577 (.cons p2179 .nil))))) (by decide +kernel)
private theorem p4164121309 : Nat.Prime 4164121309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (347010109, 1)]) (.cons p2 (.cons p3 (.cons p347010109 .nil))) (by decide +kernel)
private theorem row16131 : Covered 16131 16132 :=
  one (certified_pair (j:=16131) (d:=411) p4164120487 p4164121309 (by decide +kernel))
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p4164636911 : Nat.Prime 4164636911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (23, 1), (41, 1), (9013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p41 (.cons p9013 .nil)))))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p1041159349 : Nat.Prime 1041159349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (53, 1), (223, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p223 (.cons p2447 .nil))))) (by decide +kernel)
private theorem p4164637397 : Nat.Prime 4164637397 :=
  certified_prime (a:=2) (f:=[(2, 2), (1041159349, 1)]) (.cons p2 (.cons p1041159349 .nil)) (by decide +kernel)
private theorem row16132 : Covered 16132 16133 :=
  one (certified_pair (j:=16132) (d:=243) p4164636911 p4164637397 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1627013 : Nat.Prime 1627013 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (2969, 1)]) (.cons p2 (.cons p137 (.cons p2969 .nil))) (by decide +kernel)
private theorem p52064417 : Nat.Prime 52064417 :=
  certified_prime (a:=3) (f:=[(2, 5), (1627013, 1)]) (.cons p2 (.cons p1627013 .nil)) (by decide +kernel)
private theorem p4165153361 : Nat.Prime 4165153361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (52064417, 1)]) (.cons p2 (.cons p5 (.cons p52064417 .nil))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p6179753 : Nat.Prime 6179753 :=
  certified_prime (a:=3) (f:=[(2, 3), (281, 1), (2749, 1)]) (.cons p2 (.cons p281 (.cons p2749 .nil))) (by decide +kernel)
private theorem p4165153523 : Nat.Prime 4165153523 :=
  certified_prime (a:=2) (f:=[(2, 1), (337, 1), (6179753, 1)]) (.cons p2 (.cons p337 (.cons p6179753 .nil))) (by decide +kernel)
private theorem row16133 : Covered 16133 16134 :=
  one (certified_pair (j:=16133) (d:=81) p4165153361 p4165153523 (by decide +kernel))
private theorem p4165669441 : Nat.Prime 4165669441 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (5, 1), (19, 1), (269, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p269 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p8951 : Nat.Prime 8951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p17903 : Nat.Prime 17903 :=
  certified_prime (a:=5) (f:=[(2, 1), (8951, 1)]) (.cons p2 (.cons p8951 .nil)) (by decide +kernel)
private theorem p99182621 : Nat.Prime 99182621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (277, 1), (17903, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p17903 .nil)))) (by decide +kernel)
private theorem p4165670083 : Nat.Prime 4165670083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (99182621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p99182621 .nil)))) (by decide +kernel)
private theorem row16134 : Covered 16134 16135 :=
  one (certified_pair (j:=16134) (d:=321) p4165669441 p4165670083 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p4166185997 : Nat.Prime 4166185997 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (71, 1), (83, 1), (3607, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p83 (.cons p3607 .nil))))) (by decide +kernel)
private theorem p4044841 : Nat.Prime 4044841 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p911 .nil))))) (by decide +kernel)
private theorem p4166186231 : Nat.Prime 4166186231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (103, 1), (4044841, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p4044841 .nil)))) (by decide +kernel)
private theorem row16135 : Covered 16135 16136 :=
  one (certified_pair (j:=16135) (d:=117) p4166185997 p4166186231 (by decide +kernel))
private theorem p15149 : Nat.Prime 15149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p541 .nil))) (by decide +kernel)
private theorem p34381 : Nat.Prime 34381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p4166702153 : Nat.Prime 4166702153 :=
  certified_prime (a:=3) (f:=[(2, 3), (15149, 1), (34381, 1)]) (.cons p2 (.cons p15149 (.cons p34381 .nil))) (by decide +kernel)
private theorem p29179 : Nat.Prime 29179 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (1621, 1)]) (.cons p2 (.cons p3 (.cons p1621 .nil))) (by decide +kernel)
private theorem p71399 : Nat.Prime 71399 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (1231, 1)]) (.cons p2 (.cons p29 (.cons p1231 .nil))) (by decide +kernel)
private theorem p4166702843 : Nat.Prime 4166702843 :=
  certified_prime (a:=2) (f:=[(2, 1), (29179, 1), (71399, 1)]) (.cons p2 (.cons p29179 (.cons p71399 .nil))) (by decide +kernel)
private theorem row16136 : Covered 16136 16137 :=
  one (certified_pair (j:=16136) (d:=345) p4166702153 p4166702843 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p3185947 : Nat.Prime 3185947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (41, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p4167218677 : Nat.Prime 4167218677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (3185947, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p3185947 .nil)))) (by decide +kernel)
private theorem p4167219151 : Nat.Prime 4167219151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 8), (5, 2), (12703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12703 .nil)))) (by decide +kernel)
private theorem row16137 : Covered 16137 16138 :=
  one (certified_pair (j:=16137) (d:=237) p4167218677 p4167219151 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p27893 : Nat.Prime 27893 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (367, 1)]) (.cons p2 (.cons p19 (.cons p367 .nil))) (by decide +kernel)
private theorem p55787 : Nat.Prime 55787 :=
  certified_prime (a:=2) (f:=[(2, 1), (27893, 1)]) (.cons p2 (.cons p27893 .nil)) (by decide +kernel)
private theorem p4167735197 : Nat.Prime 4167735197 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (983, 1), (55787, 1)]) (.cons p2 (.cons p19 (.cons p983 (.cons p55787 .nil)))) (by decide +kernel)
private theorem p4167735527 : Nat.Prime 4167735527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1), (331, 1), (3571, 1)]) (.cons p2 (.cons p41 (.cons p43 (.cons p331 (.cons p3571 .nil))))) (by decide +kernel)
private theorem row16138 : Covered 16138 16139 :=
  one (certified_pair (j:=16138) (d:=165) p4167735197 p4167735527 (by decide +kernel))
private theorem p416825137 : Nat.Prime 416825137 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (7, 1), (13, 1), (23, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 (.cons p461 .nil)))))) (by decide +kernel)
private theorem p4168251371 : Nat.Prime 4168251371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (416825137, 1)]) (.cons p2 (.cons p5 (.cons p416825137 .nil))) (by decide +kernel)
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p4168252313 : Nat.Prime 4168252313 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 1), (173, 1), (13879, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p173 (.cons p13879 .nil))))) (by decide +kernel)
private theorem row16139 : Covered 16139 16140 :=
  one (certified_pair (j:=16139) (d:=471) p4168251371 p4168252313 (by decide +kernel))
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p4168768189 : Nat.Prime 4168768189 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (89, 1), (15803, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p89 (.cons p15803 .nil)))))) (by decide +kernel)
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p4168768519 : Nat.Prime 4168768519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (857, 1), (10009, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p10009 .nil)))) (by decide +kernel)
private theorem row16140 : Covered 16140 16141 :=
  one (certified_pair (j:=16140) (d:=165) p4168768189 p4168768519 (by decide +kernel))
private theorem p208464229 : Nat.Prime 208464229 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (7, 2), (59, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p2003 .nil))))) (by decide +kernel)
private theorem p2084642291 : Nat.Prime 2084642291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (208464229, 1)]) (.cons p2 (.cons p5 (.cons p208464229 .nil))) (by decide +kernel)
private theorem p4169284583 : Nat.Prime 4169284583 :=
  certified_prime (a:=5) (f:=[(2, 1), (2084642291, 1)]) (.cons p2 (.cons p2084642291 .nil)) (by decide +kernel)
private theorem p92791 : Nat.Prime 92791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p4169285213 : Nat.Prime 4169285213 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (239, 1), (92791, 1)]) (.cons p2 (.cons p47 (.cons p239 (.cons p92791 .nil)))) (by decide +kernel)
private theorem row16141 : Covered 16141 16142 :=
  one (certified_pair (j:=16141) (d:=315) p4169284583 p4169285213 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p36013 : Nat.Prime 36013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3001, 1)]) (.cons p2 (.cons p3 (.cons p3001 .nil))) (by decide +kernel)
private theorem p4169801219 : Nat.Prime 4169801219 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (277, 1), (36013, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p277 (.cons p36013 .nil))))) (by decide +kernel)
private theorem p4169801729 : Nat.Prime 4169801729 :=
  certified_prime (a:=3) (f:=[(2, 13), (37, 1), (13757, 1)]) (.cons p2 (.cons p37 (.cons p13757 .nil))) (by decide +kernel)
private theorem row16142 : Covered 16142 16143 :=
  one (certified_pair (j:=16142) (d:=255) p4169801219 p4169801729 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4170317383 : Nat.Prime 4170317383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (11, 1), (421, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p421 (.cons p1021 .nil)))))) (by decide +kernel)
private theorem p4170318781 : Nat.Prime 4170318781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (157, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p157 (.cons p8353 .nil)))))) (by decide +kernel)
private theorem row16143 : Covered 16143 16144 :=
  one (certified_pair (j:=16143) (d:=699) p4170317383 p4170318781 (by decide +kernel))
private theorem p16141 : Nat.Prime 16141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p4170834401 : Nat.Prime 4170834401 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 2), (17, 1), (19, 1), (16141, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p16141 .nil))))) (by decide +kernel)
private theorem p284233 : Nat.Prime 284233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p911 .nil)))) (by decide +kernel)
private theorem p4170835043 : Nat.Prime 4170835043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (29, 1), (284233, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p29 (.cons p284233 .nil))))) (by decide +kernel)
private theorem row16144 : Covered 16144 16145 :=
  one (certified_pair (j:=16144) (d:=321) p4170834401 p4170835043 (by decide +kernel))
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p4171351259 : Nat.Prime 4171351259 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (67, 1), (269, 1), (3733, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p269 (.cons p3733 .nil))))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1343863 : Nat.Prime 1343863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (5743, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5743 .nil)))) (by decide +kernel)
private theorem p5375453 : Nat.Prime 5375453 :=
  certified_prime (a:=2) (f:=[(2, 2), (1343863, 1)]) (.cons p2 (.cons p1343863 .nil)) (by decide +kernel)
private theorem p4171351529 : Nat.Prime 4171351529 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (5375453, 1)]) (.cons p2 (.cons p97 (.cons p5375453 .nil))) (by decide +kernel)
private theorem row16145 : Covered 16145 16146 :=
  one (certified_pair (j:=16145) (d:=135) p4171351259 p4171351529 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p4730009 : Nat.Prime 4730009 :=
  certified_prime (a:=3) (f:=[(2, 3), (463, 1), (1277, 1)]) (.cons p2 (.cons p463 (.cons p1277 .nil))) (by decide +kernel)
private theorem p4171867939 : Nat.Prime 4171867939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (4730009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4730009 .nil)))) (by decide +kernel)
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p505313 : Nat.Prime 505313 :=
  certified_prime (a:=3) (f:=[(2, 5), (15791, 1)]) (.cons p2 (.cons p15791 .nil)) (by decide +kernel)
private theorem p1010627 : Nat.Prime 1010627 :=
  certified_prime (a:=2) (f:=[(2, 1), (505313, 1)]) (.cons p2 (.cons p505313 .nil)) (by decide +kernel)
private theorem p4171868257 : Nat.Prime 4171868257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43, 1), (1010627, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1010627 .nil)))) (by decide +kernel)
private theorem row16146 : Covered 16146 16147 :=
  one (certified_pair (j:=16146) (d:=159) p4171867939 p4171868257 (by decide +kernel))
private theorem p4172384687 : Nat.Prime 4172384687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (43, 1), (191, 1), (461, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p43 (.cons p191 (.cons p461 .nil)))))) (by decide +kernel)
private theorem p409861 : Nat.Prime 409861 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 4), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p4172384981 : Nat.Prime 4172384981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (509, 1), (409861, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p409861 .nil)))) (by decide +kernel)
private theorem row16147 : Covered 16147 16148 :=
  one (certified_pair (j:=16147) (d:=147) p4172384687 p4172384981 (by decide +kernel))
private theorem p25873 : Nat.Prime 25873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4172900933 : Nat.Prime 4172900933 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (661, 1), (25873, 1)]) (.cons p2 (.cons p61 (.cons p661 (.cons p25873 .nil)))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p205663 : Nat.Prime 205663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4172902271 : Nat.Prime 4172902271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2029, 1), (205663, 1)]) (.cons p2 (.cons p5 (.cons p2029 (.cons p205663 .nil)))) (by decide +kernel)
private theorem row16148 : Covered 16148 16149 :=
  one (certified_pair (j:=16148) (d:=669) p4172900933 p4172902271 (by decide +kernel))
private theorem p154571 : Nat.Prime 154571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p3091421 : Nat.Prime 3091421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (154571, 1)]) (.cons p2 (.cons p5 (.cons p154571 .nil))) (by decide +kernel)
private theorem p4173418351 : Nat.Prime 4173418351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (3091421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3091421 .nil)))) (by decide +kernel)
private theorem p49683553 : Nat.Prime 49683553 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (673, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p673 (.cons p769 .nil)))) (by decide +kernel)
private theorem p4173418453 : Nat.Prime 4173418453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (49683553, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p49683553 .nil)))) (by decide +kernel)
private theorem row16149 : Covered 16149 16150 :=
  one (certified_pair (j:=16149) (d:=51) p4173418351 p4173418453 (by decide +kernel))
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p4173935099 : Nat.Prime 4173935099 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (1103, 1), (6547, 1)]) (.cons p2 (.cons p17 (.cons p1103 (.cons p6547 .nil)))) (by decide +kernel)
private theorem p4173935369 : Nat.Prime 4173935369 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (139, 1), (229, 1), (443, 1)]) (.cons p2 (.cons p37 (.cons p139 (.cons p229 (.cons p443 .nil))))) (by decide +kernel)
private theorem row16150 : Covered 16150 16151 :=
  one (certified_pair (j:=16150) (d:=135) p4173935099 p4173935369 (by decide +kernel))
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p165469 : Nat.Prime 165469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13789, 1)]) (.cons p2 (.cons p3 (.cons p13789 .nil))) (by decide +kernel)
private theorem p4174451933 : Nat.Prime 4174451933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (53, 1), (165469, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 (.cons p165469 .nil))))) (by decide +kernel)
private theorem p41729 : Nat.Prime 41729 :=
  certified_prime (a:=3) (f:=[(2, 8), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p83459 : Nat.Prime 83459 :=
  certified_prime (a:=2) (f:=[(2, 1), (41729, 1)]) (.cons p2 (.cons p41729 .nil)) (by decide +kernel)
private theorem p4174452263 : Nat.Prime 4174452263 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (281, 1), (83459, 1)]) (.cons p2 (.cons p89 (.cons p281 (.cons p83459 .nil)))) (by decide +kernel)
private theorem row16151 : Covered 16151 16152 :=
  one (certified_pair (j:=16151) (d:=165) p4174451933 p4174452263 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4174968139 : Nat.Prime 4174968139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (139, 1), (571, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p571 (.cons p797 .nil)))))) (by decide +kernel)
private theorem p21313 : Nat.Prime 21313 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p468887 : Nat.Prime 468887 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (21313, 1)]) (.cons p2 (.cons p11 (.cons p21313 .nil))) (by decide +kernel)
private theorem p4174969849 : Nat.Prime 4174969849 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (53, 1), (468887, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p468887 .nil))))) (by decide +kernel)
private theorem row16152 : Covered 16152 16153 :=
  one (certified_pair (j:=16152) (d:=855) p4174968139 p4174969849 (by decide +kernel))
private theorem p1043871469 : Nat.Prime 1043871469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2), (23, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p569 .nil))))) (by decide +kernel)
private theorem p4175485877 : Nat.Prime 4175485877 :=
  certified_prime (a:=2) (f:=[(2, 2), (1043871469, 1)]) (.cons p2 (.cons p1043871469 .nil)) (by decide +kernel)
private theorem p2087742983 : Nat.Prime 2087742983 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (37, 1), (157, 1), (601, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p37 (.cons p157 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p4175485967 : Nat.Prime 4175485967 :=
  certified_prime (a:=5) (f:=[(2, 1), (2087742983, 1)]) (.cons p2 (.cons p2087742983 .nil)) (by decide +kernel)
private theorem row16153 : Covered 16153 16154 :=
  one (certified_pair (j:=16153) (d:=45) p4175485877 p4175485967 (by decide +kernel))
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p4176002573 : Nat.Prime 4176002573 :=
  certified_prime (a:=13) (f:=[(2, 2), (7, 1), (83, 1), (463, 1), (3881, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p463 (.cons p3881 .nil))))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p14400011 : Nat.Prime 14400011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (337, 1), (4273, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p4273 .nil)))) (by decide +kernel)
private theorem p4176003191 : Nat.Prime 4176003191 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (29, 1), (14400011, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p14400011 .nil)))) (by decide +kernel)
private theorem row16154 : Covered 16154 16155 :=
  one (certified_pair (j:=16154) (d:=309) p4176002573 p4176003191 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p139217329 : Nat.Prime 139217329 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (359, 1), (2693, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p2693 .nil)))) (by decide +kernel)
private theorem p4176519871 : Nat.Prime 4176519871 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (139217329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139217329 .nil)))) (by decide +kernel)
private theorem p10771 : Nat.Prime 10771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 .nil)))) (by decide +kernel)
private theorem p4176519877 : Nat.Prime 4176519877 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (10771, 2)]) (.cons p2 (.cons p3 (.cons p10771 .nil))) (by decide +kernel)
private theorem row16155 : Covered 16155 16156 :=
  one (certified_pair (j:=16155) (d:=3) p4176519871 p4176519877 (by decide +kernel))
private theorem p2171017 : Nat.Prime 2171017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (19, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4177036709 : Nat.Prime 4177036709 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (37, 1), (2171017, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p2171017 .nil)))) (by decide +kernel)
private theorem p1537937 : Nat.Prime 1537937 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (5059, 1)]) (.cons p2 (.cons p19 (.cons p5059 .nil))) (by decide +kernel)
private theorem p21531119 : Nat.Prime 21531119 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1537937, 1)]) (.cons p2 (.cons p7 (.cons p1537937 .nil))) (by decide +kernel)
private theorem p4177037087 : Nat.Prime 4177037087 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (21531119, 1)]) (.cons p2 (.cons p97 (.cons p21531119 .nil))) (by decide +kernel)
private theorem row16156 : Covered 16156 16157 :=
  one (certified_pair (j:=16156) (d:=189) p4177036709 p4177037087 (by decide +kernel))
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1765661 : Nat.Prime 1765661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (6791, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p6791 .nil)))) (by decide +kernel)
private theorem p4177553927 : Nat.Prime 4177553927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 2), (1765661, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1765661 .nil)))) (by decide +kernel)
private theorem p62129 : Nat.Prime 62129 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (353, 1)]) (.cons p2 (.cons p11 (.cons p353 .nil))) (by decide +kernel)
private theorem p208877699 : Nat.Prime 208877699 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 2), (62129, 1)]) (.cons p2 (.cons p41 (.cons p62129 .nil))) (by decide +kernel)
private theorem p4177553981 : Nat.Prime 4177553981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (208877699, 1)]) (.cons p2 (.cons p5 (.cons p208877699 .nil))) (by decide +kernel)
private theorem row16157 : Covered 16157 16158 :=
  one (certified_pair (j:=16157) (d:=27) p4177553927 p4177553981 (by decide +kernel))
private theorem p20129 : Nat.Prime 20129 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p281807 : Nat.Prime 281807 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (20129, 1)]) (.cons p2 (.cons p7 (.cons p20129 .nil))) (by decide +kernel)
private theorem p4178070583 : Nat.Prime 4178070583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (353, 1), (281807, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 (.cons p281807 .nil))))) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p4178071501 : Nat.Prime 4178071501 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 3), (19, 1), (31, 1), (4729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p4729 .nil)))))) (by decide +kernel)
private theorem row16158 : Covered 16158 16159 :=
  one (certified_pair (j:=16158) (d:=459) p4178070583 p4178071501 (by decide +kernel))
private theorem p1020163 : Nat.Prime 1020163 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p29 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p16322609 : Nat.Prime 16322609 :=
  certified_prime (a:=3) (f:=[(2, 4), (1020163, 1)]) (.cons p2 (.cons p1020163 .nil)) (by decide +kernel)
private theorem p130580873 : Nat.Prime 130580873 :=
  certified_prime (a:=3) (f:=[(2, 3), (16322609, 1)]) (.cons p2 (.cons p16322609 .nil)) (by decide +kernel)
private theorem p4178587937 : Nat.Prime 4178587937 :=
  certified_prime (a:=3) (f:=[(2, 5), (130580873, 1)]) (.cons p2 (.cons p130580873 .nil)) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p10657 : Nat.Prime 10657 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p4178588387 : Nat.Prime 4178588387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (4001, 1), (10657, 1)]) (.cons p2 (.cons p7 (.cons p4001 (.cons p10657 .nil)))) (by decide +kernel)
private theorem row16159 : Covered 16159 16160 :=
  one (certified_pair (j:=16159) (d:=225) p4178587937 p4178588387 (by decide +kernel))
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p103669 : Nat.Prime 103669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (53, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p163 .nil)))) (by decide +kernel)
private theorem p4179104729 : Nat.Prime 4179104729 :=
  certified_prime (a:=3) (f:=[(2, 3), (5039, 1), (103669, 1)]) (.cons p2 (.cons p5039 (.cons p103669 .nil))) (by decide +kernel)
private theorem p4179105899 : Nat.Prime 4179105899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (73, 1), (151, 1), (907, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p73 (.cons p151 (.cons p907 .nil)))))) (by decide +kernel)
private theorem row16160 : Covered 16160 16161 :=
  one (certified_pair (j:=16160) (d:=585) p4179104729 p4179105899 (by decide +kernel))
private theorem p4179622177 : Nat.Prime 4179622177 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (17, 1), (317, 1), (2693, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p317 (.cons p2693 .nil))))) (by decide +kernel)
private theorem p36871 : Nat.Prime 36871 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p4179622819 : Nat.Prime 4179622819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2699, 1), (36871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2699 (.cons p36871 .nil))))) (by decide +kernel)
private theorem row16161 : Covered 16161 16162 :=
  one (certified_pair (j:=16161) (d:=321) p4179622177 p4179622819 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p4180139699 : Nat.Prime 4180139699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (241, 1), (457, 1), (2711, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p457 (.cons p2711 .nil))))) (by decide +kernel)
private theorem p224449 : Nat.Prime 224449 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 .nil)))) (by decide +kernel)
private theorem p2693389 : Nat.Prime 2693389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (224449, 1)]) (.cons p2 (.cons p3 (.cons p224449 .nil))) (by decide +kernel)
private theorem p4180139729 : Nat.Prime 4180139729 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1), (2693389, 1)]) (.cons p2 (.cons p97 (.cons p2693389 .nil))) (by decide +kernel)
private theorem row16162 : Covered 16162 16163 :=
  one (certified_pair (j:=16162) (d:=15) p4180139699 p4180139729 (by decide +kernel))
private theorem p14930917 : Nat.Prime 14930917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 2), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p4180656761 : Nat.Prime 4180656761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (14930917, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14930917 .nil)))) (by decide +kernel)
private theorem p9511 : Nat.Prime 9511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 .nil)))) (by decide +kernel)
private theorem p2111443 : Nat.Prime 2111443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (9511, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p9511 .nil)))) (by decide +kernel)
private theorem p190029871 : Nat.Prime 190029871 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (2111443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2111443 .nil)))) (by decide +kernel)
private theorem p4180657163 : Nat.Prime 4180657163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (190029871, 1)]) (.cons p2 (.cons p11 (.cons p190029871 .nil))) (by decide +kernel)
private theorem row16163 : Covered 16163 16164 :=
  one (certified_pair (j:=16163) (d:=201) p4180656761 p4180657163 (by decide +kernel))
private theorem p950699 : Nat.Prime 950699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (89, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4181174203 : Nat.Prime 4181174203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (733, 1), (950699, 1)]) (.cons p2 (.cons p3 (.cons p733 (.cons p950699 .nil)))) (by decide +kernel)
private theorem p4181174281 : Nat.Prime 4181174281 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (73, 1), (389, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p389 (.cons p409 .nil)))))) (by decide +kernel)
private theorem row16164 : Covered 16164 16165 :=
  one (certified_pair (j:=16164) (d:=39) p4181174203 p4181174281 (by decide +kernel))
private theorem p10259 : Nat.Prime 10259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p23 (.cons p223 .nil))) (by decide +kernel)
private theorem p4181691509 : Nat.Prime 4181691509 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (563, 1), (10259, 1)]) (.cons p2 (.cons p181 (.cons p563 (.cons p10259 .nil)))) (by decide +kernel)
private theorem p4181691599 : Nat.Prime 4181691599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (41, 1), (229, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p41 (.cons p229 (.cons p1097 .nil)))))) (by decide +kernel)
private theorem row16165 : Covered 16165 16166 :=
  one (certified_pair (j:=16165) (d:=45) p4181691509 p4181691599 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4182208553 : Nat.Prime 4182208553 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (43, 1), (127, 1), (3301, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p127 (.cons p3301 .nil))))) (by decide +kernel)
private theorem p221047 : Nat.Prime 221047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p277 .nil))))) (by decide +kernel)
private theorem p2091104621 : Nat.Prime 2091104621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (43, 1), (221047, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 (.cons p221047 .nil))))) (by decide +kernel)
private theorem p4182209243 : Nat.Prime 4182209243 :=
  certified_prime (a:=2) (f:=[(2, 1), (2091104621, 1)]) (.cons p2 (.cons p2091104621 .nil)) (by decide +kernel)
private theorem row16166 : Covered 16166 16167 :=
  one (certified_pair (j:=16166) (d:=345) p4182208553 p4182209243 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2691587 : Nat.Prime 2691587 :=
  certified_prime (a:=2) (f:=[(2, 1), (773, 1), (1741, 1)]) (.cons p2 (.cons p773 (.cons p1741 .nil))) (by decide +kernel)
private theorem p4182726199 : Nat.Prime 4182726199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (2691587, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p2691587 .nil))))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6115097 : Nat.Prime 6115097 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (4523, 1)]) (.cons p2 (.cons p13 (.cons p4523 .nil))) (by decide +kernel)
private theorem p4182726349 : Nat.Prime 4182726349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (6115097, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6115097 .nil)))) (by decide +kernel)
private theorem row16167 : Covered 16167 16168 :=
  one (certified_pair (j:=16167) (d:=75) p4182726199 p4182726349 (by decide +kernel))
private theorem p52290541 : Nat.Prime 52290541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (449, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p449 (.cons p647 .nil))))) (by decide +kernel)
private theorem p2091621641 : Nat.Prime 2091621641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (52290541, 1)]) (.cons p2 (.cons p5 (.cons p52290541 .nil))) (by decide +kernel)
private theorem p4183243283 : Nat.Prime 4183243283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2091621641, 1)]) (.cons p2 (.cons p2091621641 .nil)) (by decide +kernel)
private theorem p80447 : Nat.Prime 80447 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p52290551 : Nat.Prime 52290551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (13, 1), (80447, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p80447 .nil)))) (by decide +kernel)
private theorem p4183244081 : Nat.Prime 4183244081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (52290551, 1)]) (.cons p2 (.cons p5 (.cons p52290551 .nil))) (by decide +kernel)
private theorem row16168 : Covered 16168 16169 :=
  one (certified_pair (j:=16168) (d:=399) p4183243283 p4183244081 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p42473 : Nat.Prime 42473 :=
  certified_prime (a:=3) (f:=[(2, 3), (5309, 1)]) (.cons p2 (.cons p5309 .nil)) (by decide +kernel)
private theorem p4183760393 : Nat.Prime 4183760393 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1759, 1), (42473, 1)]) (.cons p2 (.cons p7 (.cons p1759 (.cons p42473 .nil)))) (by decide +kernel)
private theorem p120223 : Nat.Prime 120223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (6679, 1)]) (.cons p2 (.cons p3 (.cons p6679 .nil))) (by decide +kernel)
private theorem p2885353 : Nat.Prime 2885353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (120223, 1)]) (.cons p2 (.cons p3 (.cons p120223 .nil))) (by decide +kernel)
private theorem p4183761851 : Nat.Prime 4183761851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1), (2885353, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p2885353 .nil)))) (by decide +kernel)
private theorem row16169 : Covered 16169 16170 :=
  one (certified_pair (j:=16169) (d:=729) p4183760393 p4183761851 (by decide +kernel))
private theorem p9091 : Nat.Prime 9091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p4184278207 : Nat.Prime 4184278207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (1871, 1), (9091, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1871 (.cons p9091 .nil))))) (by decide +kernel)
private theorem p46993 : Nat.Prime 46993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p187973 : Nat.Prime 187973 :=
  certified_prime (a:=2) (f:=[(2, 2), (46993, 1)]) (.cons p2 (.cons p46993 .nil)) (by decide +kernel)
private theorem p4184278981 : Nat.Prime 4184278981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (53, 1), (187973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p187973 .nil)))))) (by decide +kernel)
private theorem row16170 : Covered 16170 16171 :=
  one (certified_pair (j:=16170) (d:=387) p4184278207 p4184278981 (by decide +kernel))
private theorem p609673 : Nat.Prime 609673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p191 .nil))))) (by decide +kernel)
private theorem p7316077 : Nat.Prime 7316077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (609673, 1)]) (.cons p2 (.cons p3 (.cons p609673 .nil))) (by decide +kernel)
private theorem p2092398023 : Nat.Prime 2092398023 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (7316077, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p7316077 .nil)))) (by decide +kernel)
private theorem p4184796047 : Nat.Prime 4184796047 :=
  certified_prime (a:=5) (f:=[(2, 1), (2092398023, 1)]) (.cons p2 (.cons p2092398023 .nil)) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p4184796149 : Nat.Prime 4184796149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (67, 1), (163, 1), (7369, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p163 (.cons p7369 .nil))))) (by decide +kernel)
private theorem row16171 : Covered 16171 16172 :=
  one (certified_pair (j:=16171) (d:=51) p4184796047 p4184796149 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p32083 : Nat.Prime 32083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5347, 1)]) (.cons p2 (.cons p3 (.cons p5347 .nil))) (by decide +kernel)
private theorem p192499 : Nat.Prime 192499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (32083, 1)]) (.cons p2 (.cons p3 (.cons p32083 .nil))) (by decide +kernel)
private theorem p4185313259 : Nat.Prime 4185313259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1553, 1), (192499, 1)]) (.cons p2 (.cons p7 (.cons p1553 (.cons p192499 .nil)))) (by decide +kernel)
private theorem p8317 : Nat.Prime 8317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p62903 : Nat.Prime 62903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4493, 1)]) (.cons p2 (.cons p7 (.cons p4493 .nil))) (by decide +kernel)
private theorem p4185314009 : Nat.Prime 4185314009 :=
  certified_prime (a:=3) (f:=[(2, 3), (8317, 1), (62903, 1)]) (.cons p2 (.cons p8317 (.cons p62903 .nil))) (by decide +kernel)
private theorem row16172 : Covered 16172 16173 :=
  one (certified_pair (j:=16172) (d:=375) p4185313259 p4185314009 (by decide +kernel))
private theorem p174409633 : Nat.Prime 174409633 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (337, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p599 .nil)))) (by decide +kernel)
private theorem p4185831193 : Nat.Prime 4185831193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (174409633, 1)]) (.cons p2 (.cons p3 (.cons p174409633 .nil))) (by decide +kernel)
private theorem p48413 : Nat.Prime 48413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p96827 : Nat.Prime 96827 :=
  certified_prime (a:=2) (f:=[(2, 1), (48413, 1)]) (.cons p2 (.cons p48413 .nil)) (by decide +kernel)
private theorem p4185831211 : Nat.Prime 4185831211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (131, 1), (96827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p131 (.cons p96827 .nil)))))) (by decide +kernel)
private theorem row16173 : Covered 16173 16174 :=
  one (certified_pair (j:=16173) (d:=9) p4185831193 p4185831211 (by decide +kernel))
private theorem p49009 : Nat.Prime 49009 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p4186348781 : Nat.Prime 4186348781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (4271, 1), (49009, 1)]) (.cons p2 (.cons p5 (.cons p4271 (.cons p49009 .nil)))) (by decide +kernel)
private theorem p868537 : Nat.Prime 868537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (4021, 1)]) (.cons p2 (.cons p3 (.cons p4021 .nil))) (by decide +kernel)
private theorem p8685371 : Nat.Prime 8685371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (868537, 1)]) (.cons p2 (.cons p5 (.cons p868537 .nil))) (by decide +kernel)
private theorem p4186348823 : Nat.Prime 4186348823 :=
  certified_prime (a:=5) (f:=[(2, 1), (241, 1), (8685371, 1)]) (.cons p2 (.cons p241 (.cons p8685371 .nil))) (by decide +kernel)
private theorem row16174 : Covered 16174 16175 :=
  one (certified_pair (j:=16174) (d:=21) p4186348781 p4186348823 (by decide +kernel))
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p2903513 : Nat.Prime 2903513 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (5417, 1)]) (.cons p2 (.cons p67 (.cons p5417 .nil))) (by decide +kernel)
private theorem p4186865747 : Nat.Prime 4186865747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (103, 1), (2903513, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p2903513 .nil)))) (by decide +kernel)
private theorem p42793 : Nat.Prime 42793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p1783 .nil))) (by decide +kernel)
private theorem p4186867121 : Nat.Prime 4186867121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1223, 1), (42793, 1)]) (.cons p2 (.cons p5 (.cons p1223 (.cons p42793 .nil)))) (by decide +kernel)
private theorem row16175 : Covered 16175 16176 :=
  one (certified_pair (j:=16175) (d:=687) p4186865747 p4186867121 (by decide +kernel))
private theorem p8408401 : Nat.Prime 8408401 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (7, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 .nil)))))) (by decide +kernel)
private theorem p4187383699 : Nat.Prime 4187383699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (8408401, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p8408401 .nil)))) (by decide +kernel)
private theorem p4187384497 : Nat.Prime 4187384497 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (89, 1), (397, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p397 (.cons p823 .nil))))) (by decide +kernel)
private theorem row16176 : Covered 16176 16177 :=
  one (certified_pair (j:=16176) (d:=399) p4187383699 p4187384497 (by decide +kernel))
private theorem p4187901167 : Nat.Prime 4187901167 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (37, 1), (1171, 1), (1559, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p1171 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p96451 : Nat.Prime 96451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p643 .nil)))) (by decide +kernel)
private theorem p4187902421 : Nat.Prime 4187902421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (167, 1), (96451, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p167 (.cons p96451 .nil))))) (by decide +kernel)
private theorem row16177 : Covered 16177 16178 :=
  one (certified_pair (j:=16177) (d:=627) p4187901167 p4187902421 (by decide +kernel))
private theorem p123188809 : Nat.Prime 123188809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (43, 1), (79, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p79 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p4188419507 : Nat.Prime 4188419507 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (123188809, 1)]) (.cons p2 (.cons p17 (.cons p123188809 .nil))) (by decide +kernel)
private theorem p1010719 : Nat.Prime 1010719 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 4), (17, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p367 .nil)))) (by decide +kernel)
private theorem p4188419537 : Nat.Prime 4188419537 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (37, 1), (1010719, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1010719 .nil)))) (by decide +kernel)
private theorem row16178 : Covered 16178 16179 :=
  one (certified_pair (j:=16178) (d:=15) p4188419507 p4188419537 (by decide +kernel))
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1065887 : Nat.Prime 1065887 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (6421, 1)]) (.cons p2 (.cons p83 (.cons p6421 .nil))) (by decide +kernel)
private theorem p4188935911 : Nat.Prime 4188935911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (131, 1), (1065887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p1065887 .nil))))) (by decide +kernel)
private theorem p760519 : Nat.Prime 760519 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (23, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p167 .nil))))) (by decide +kernel)
private theorem p4188938653 : Nat.Prime 4188938653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (17, 1), (760519, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p760519 .nil)))) (by decide +kernel)
private theorem row16179 : Covered 16179 16180 :=
  one (certified_pair (j:=16179) (d:=1371) p4188935911 p4188938653 (by decide +kernel))
private theorem p72227 : Nat.Prime 72227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4189454909 : Nat.Prime 4189454909 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (853, 1), (72227, 1)]) (.cons p2 (.cons p17 (.cons p853 (.cons p72227 .nil)))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p4189455239 : Nat.Prime 4189455239 :=
  certified_prime (a:=7) (f:=[(2, 1), (307, 1), (971, 1), (7027, 1)]) (.cons p2 (.cons p307 (.cons p971 (.cons p7027 .nil)))) (by decide +kernel)
private theorem row16180 : Covered 16180 16181 :=
  one (certified_pair (j:=16180) (d:=165) p4189454909 p4189455239 (by decide +kernel))
private theorem p261873301 : Nat.Prime 261873301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (83, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 (.cons p809 .nil)))))) (by decide +kernel)
private theorem p4189972817 : Nat.Prime 4189972817 :=
  certified_prime (a:=3) (f:=[(2, 4), (261873301, 1)]) (.cons p2 (.cons p261873301 .nil)) (by decide +kernel)
private theorem p2094986489 : Nat.Prime 2094986489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (149, 1), (5839, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p149 (.cons p5839 .nil))))) (by decide +kernel)
private theorem p4189972979 : Nat.Prime 4189972979 :=
  certified_prime (a:=2) (f:=[(2, 1), (2094986489, 1)]) (.cons p2 (.cons p2094986489 .nil)) (by decide +kernel)
private theorem row16181 : Covered 16181 16182 :=
  one (certified_pair (j:=16181) (d:=81) p4189972817 p4189972979 (by decide +kernel))
private theorem p4190490547 : Nat.Prime 4190490547 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (29, 1), (139, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p29 (.cons p139 (.cons p829 .nil))))))) (by decide +kernel)
private theorem p11243 : Nat.Prime 11243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4190490961 : Nat.Prime 4190490961 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (1553, 1), (11243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1553 (.cons p11243 .nil))))) (by decide +kernel)
private theorem row16182 : Covered 16182 16183 :=
  one (certified_pair (j:=16182) (d:=207) p4190490547 p4190490961 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p4191007673 : Nat.Prime 4191007673 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (73, 1), (107, 1), (1427, 1)]) (.cons p2 (.cons p47 (.cons p73 (.cons p107 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p11327053 : Nat.Prime 11327053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (29, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p269 .nil))))) (by decide +kernel)
private theorem p4191009611 : Nat.Prime 4191009611 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (37, 1), (11327053, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p11327053 .nil)))) (by decide +kernel)
private theorem row16183 : Covered 16183 16184 :=
  one (certified_pair (j:=16183) (d:=969) p4191007673 p4191009611 (by decide +kernel))
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p8918141 : Nat.Prime 8918141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (5791, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p5791 .nil))))) (by decide +kernel)
private theorem p4191526271 : Nat.Prime 4191526271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (8918141, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p8918141 .nil)))) (by decide +kernel)
private theorem p78241 : Nat.Prime 78241 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p4191526853 : Nat.Prime 4191526853 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (227, 1), (78241, 1)]) (.cons p2 (.cons p59 (.cons p227 (.cons p78241 .nil)))) (by decide +kernel)
private theorem row16184 : Covered 16184 16185 :=
  one (certified_pair (j:=16184) (d:=291) p4191526271 p4191526853 (by decide +kernel))
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p43667123 : Nat.Prime 43667123 :=
  certified_prime (a:=2) (f:=[(2, 1), (1873, 1), (11657, 1)]) (.cons p2 (.cons p1873 (.cons p11657 .nil))) (by decide +kernel)
private theorem p4192043809 : Nat.Prime 4192043809 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (43667123, 1)]) (.cons p2 (.cons p3 (.cons p43667123 .nil))) (by decide +kernel)
private theorem p98641 : Nat.Prime 98641 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p4192045219 : Nat.Prime 4192045219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (787, 1), (98641, 1)]) (.cons p2 (.cons p3 (.cons p787 (.cons p98641 .nil)))) (by decide +kernel)
private theorem row16185 : Covered 16185 16186 :=
  one (certified_pair (j:=16185) (d:=705) p4192043809 p4192045219 (by decide +kernel))
private theorem p149734369 : Nat.Prime 149734369 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 2), (7, 1), (17, 2), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p257 .nil))))) (by decide +kernel)
private theorem p4192562333 : Nat.Prime 4192562333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (149734369, 1)]) (.cons p2 (.cons p7 (.cons p149734369 .nil))) (by decide +kernel)
private theorem p1349827 : Nat.Prime 1349827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (367, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p613 .nil)))) (by decide +kernel)
private theorem p4192562663 : Nat.Prime 4192562663 :=
  certified_prime (a:=5) (f:=[(2, 1), (1553, 1), (1349827, 1)]) (.cons p2 (.cons p1553 (.cons p1349827 .nil))) (by decide +kernel)
private theorem row16186 : Covered 16186 16187 :=
  one (certified_pair (j:=16186) (d:=165) p4192562333 p4192562663 (by decide +kernel))
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p2096539979 : Nat.Prime 2096539979 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 3), (29, 1), (16453, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p16453 .nil)))) (by decide +kernel)
private theorem p4193079959 : Nat.Prime 4193079959 :=
  certified_prime (a:=17) (f:=[(2, 1), (2096539979, 1)]) (.cons p2 (.cons p2096539979 .nil)) (by decide +kernel)
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p95297297 : Nat.Prime 95297297 :=
  certified_prime (a:=3) (f:=[(2, 4), (457, 1), (13033, 1)]) (.cons p2 (.cons p457 (.cons p13033 .nil))) (by decide +kernel)
private theorem p4193081069 : Nat.Prime 4193081069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (95297297, 1)]) (.cons p2 (.cons p11 (.cons p95297297 .nil))) (by decide +kernel)
private theorem row16187 : Covered 16187 16188 :=
  one (certified_pair (j:=16187) (d:=555) p4193079959 p4193081069 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p4193598151 : Nat.Prime 4193598151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (73, 1), (6079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 (.cons p6079 .nil)))))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p1941481 : Nat.Prime 1941481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (5393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5393 .nil)))) (by decide +kernel)
private theorem p349466581 : Nat.Prime 349466581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1941481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1941481 .nil)))) (by decide +kernel)
private theorem p4193598973 : Nat.Prime 4193598973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (349466581, 1)]) (.cons p2 (.cons p3 (.cons p349466581 .nil))) (by decide +kernel)
private theorem row16188 : Covered 16188 16189 :=
  one (certified_pair (j:=16188) (d:=411) p4193598151 p4193598973 (by decide +kernel))
private theorem p4194116051 : Nat.Prime 4194116051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (19, 2), (317, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p317 (.cons p733 .nil))))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p57097 : Nat.Prime 57097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4194117233 : Nat.Prime 4194117233 :=
  certified_prime (a:=3) (f:=[(2, 4), (4591, 1), (57097, 1)]) (.cons p2 (.cons p4591 (.cons p57097 .nil))) (by decide +kernel)
private theorem row16189 : Covered 16189 16190 :=
  one (certified_pair (j:=16189) (d:=591) p4194116051 p4194117233 (by decide +kernel))
private theorem p1762451 : Nat.Prime 1762451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p349 .nil)))) (by decide +kernel)
private theorem p3524903 : Nat.Prime 3524903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1762451, 1)]) (.cons p2 (.cons p1762451 .nil)) (by decide +kernel)
private theorem p4194634571 : Nat.Prime 4194634571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (3524903, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p3524903 .nil))))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p4194634937 : Nat.Prime 4194634937 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (29, 1), (227, 1), (3463, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p227 (.cons p3463 .nil))))) (by decide +kernel)
private theorem row16190 : Covered 16190 16191 :=
  one (certified_pair (j:=16190) (d:=183) p4194634571 p4194634937 (by decide +kernel))
private theorem p17851 : Nat.Prime 17851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p214213 : Nat.Prime 214213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17851, 1)]) (.cons p2 (.cons p3 (.cons p17851 .nil))) (by decide +kernel)
private theorem p856853 : Nat.Prime 856853 :=
  certified_prime (a:=2) (f:=[(2, 2), (214213, 1)]) (.cons p2 (.cons p214213 .nil)) (by decide +kernel)
private theorem p233064017 : Nat.Prime 233064017 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (856853, 1)]) (.cons p2 (.cons p17 (.cons p856853 .nil))) (by decide +kernel)
private theorem p4195152307 : Nat.Prime 4195152307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (233064017, 1)]) (.cons p2 (.cons p3 (.cons p233064017 .nil))) (by decide +kernel)
private theorem p4195153489 : Nat.Prime 4195153489 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (19, 1), (61, 1), (73, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p73 (.cons p1033 .nil)))))) (by decide +kernel)
private theorem row16191 : Covered 16191 16192 :=
  one (certified_pair (j:=16191) (d:=591) p4195152307 p4195153489 (by decide +kernel))
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p2097835409 : Nat.Prime 2097835409 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (1103, 1), (4099, 1)]) (.cons p2 (.cons p29 (.cons p1103 (.cons p4099 .nil)))) (by decide +kernel)
private theorem p4195670819 : Nat.Prime 4195670819 :=
  certified_prime (a:=2) (f:=[(2, 1), (2097835409, 1)]) (.cons p2 (.cons p2097835409 .nil)) (by decide +kernel)
private theorem p665557 : Nat.Prime 665557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p4195671329 : Nat.Prime 4195671329 :=
  certified_prime (a:=3) (f:=[(2, 5), (197, 1), (665557, 1)]) (.cons p2 (.cons p197 (.cons p665557 .nil))) (by decide +kernel)
private theorem row16192 : Covered 16192 16193 :=
  one (certified_pair (j:=16192) (d:=255) p4195670819 p4195671329 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p4196188673 : Nat.Prime 4196188673 :=
  certified_prime (a:=3) (f:=[(2, 9), (13, 1), (229, 1), (2753, 1)]) (.cons p2 (.cons p13 (.cons p229 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p16189 : Nat.Prime 16189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3885361 : Nat.Prime 3885361 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (16189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16189 .nil)))) (by decide +kernel)
private theorem p419618989 : Nat.Prime 419618989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (3885361, 1)]) (.cons p2 (.cons p3 (.cons p3885361 .nil))) (by decide +kernel)
private theorem p4196189891 : Nat.Prime 4196189891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (419618989, 1)]) (.cons p2 (.cons p5 (.cons p419618989 .nil))) (by decide +kernel)
private theorem row16193 : Covered 16193 16194 :=
  one (certified_pair (j:=16193) (d:=609) p4196188673 p4196189891 (by decide +kernel))
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p699451231 : Nat.Prime 699451231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (127, 1), (10799, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p127 (.cons p10799 .nil)))))) (by decide +kernel)
private theorem p4196707387 : Nat.Prime 4196707387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (699451231, 1)]) (.cons p2 (.cons p3 (.cons p699451231 .nil))) (by decide +kernel)
private theorem p62273 : Nat.Prime 62273 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p139 .nil))) (by decide +kernel)
private theorem p747277 : Nat.Prime 747277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (62273, 1)]) (.cons p2 (.cons p3 (.cons p62273 .nil))) (by decide +kernel)
private theorem p174862819 : Nat.Prime 174862819 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (13, 1), (747277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p747277 .nil)))) (by decide +kernel)
private theorem p4196707657 : Nat.Prime 4196707657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (174862819, 1)]) (.cons p2 (.cons p3 (.cons p174862819 .nil))) (by decide +kernel)
private theorem row16194 : Covered 16194 16195 :=
  one (certified_pair (j:=16194) (d:=135) p4196707387 p4196707657 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p1060441 : Nat.Prime 1060441 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (8837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8837 .nil)))) (by decide +kernel)
private theorem p4197225479 : Nat.Prime 4197225479 :=
  certified_prime (a:=13) (f:=[(2, 1), (1979, 1), (1060441, 1)]) (.cons p2 (.cons p1979 (.cons p1060441 .nil))) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1049306527 : Nat.Prime 1049306527 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (73, 1), (103, 1), (7753, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p103 (.cons p7753 .nil))))) (by decide +kernel)
private theorem p4197226109 : Nat.Prime 4197226109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1049306527, 1)]) (.cons p2 (.cons p1049306527 .nil)) (by decide +kernel)
private theorem row16195 : Covered 16195 16196 :=
  one (certified_pair (j:=16195) (d:=315) p4197225479 p4197226109 (by decide +kernel))
private theorem p391873 : Nat.Prime 391873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p20377397 : Nat.Prime 20377397 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (391873, 1)]) (.cons p2 (.cons p13 (.cons p391873 .nil))) (by decide +kernel)
private theorem p4197743783 : Nat.Prime 4197743783 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (20377397, 1)]) (.cons p2 (.cons p103 (.cons p20377397 .nil))) (by decide +kernel)
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p3352831 : Nat.Prime 3352831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (8597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p8597 .nil))))) (by decide +kernel)
private theorem p4197744413 : Nat.Prime 4197744413 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (3352831, 1)]) (.cons p2 (.cons p313 (.cons p3352831 .nil))) (by decide +kernel)
private theorem row16196 : Covered 16196 16197 :=
  one (certified_pair (j:=16196) (d:=315) p4197743783 p4197744413 (by decide +kernel))
private theorem p17491 : Nat.Prime 17491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p5107373 : Nat.Prime 5107373 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (17491, 1)]) (.cons p2 (.cons p73 (.cons p17491 .nil))) (by decide +kernel)
private theorem p4198260607 : Nat.Prime 4198260607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (5107373, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p5107373 .nil)))) (by decide +kernel)
private theorem p503389 : Nat.Prime 503389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4198264261 : Nat.Prime 4198264261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (139, 1), (503389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p503389 .nil))))) (by decide +kernel)
private theorem row16197 : Covered 16197 16198 :=
  one (certified_pair (j:=16197) (d:=1827) p4198260607 p4198264261 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p47713417 : Nat.Prime 47713417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (491, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p491 (.cons p4049 .nil)))) (by decide +kernel)
private theorem p4198780697 : Nat.Prime 4198780697 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (47713417, 1)]) (.cons p2 (.cons p11 (.cons p47713417 .nil))) (by decide +kernel)
private theorem p38737 : Nat.Prime 38737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p2099390453 : Nat.Prime 2099390453 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (797, 1), (38737, 1)]) (.cons p2 (.cons p17 (.cons p797 (.cons p38737 .nil)))) (by decide +kernel)
private theorem p4198780907 : Nat.Prime 4198780907 :=
  certified_prime (a:=2) (f:=[(2, 1), (2099390453, 1)]) (.cons p2 (.cons p2099390453 .nil)) (by decide +kernel)
private theorem row16198 : Covered 16198 16199 :=
  one (certified_pair (j:=16198) (d:=105) p4198780697 p4198780907 (by decide +kernel))
private theorem p43597 : Nat.Prime 43597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p174389 : Nat.Prime 174389 :=
  certified_prime (a:=2) (f:=[(2, 2), (43597, 1)]) (.cons p2 (.cons p43597 .nil)) (by decide +kernel)
private theorem p348779 : Nat.Prime 348779 :=
  certified_prime (a:=2) (f:=[(2, 1), (174389, 1)]) (.cons p2 (.cons p174389 .nil)) (by decide +kernel)
private theorem p2099649581 : Nat.Prime 2099649581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (43, 1), (348779, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p348779 .nil))))) (by decide +kernel)
private theorem p4199299163 : Nat.Prime 4199299163 :=
  certified_prime (a:=2) (f:=[(2, 1), (2099649581, 1)]) (.cons p2 (.cons p2099649581 .nil)) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p37057 : Nat.Prime 37057 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p4199299241 : Nat.Prime 4199299241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2833, 1), (37057, 1)]) (.cons p2 (.cons p5 (.cons p2833 (.cons p37057 .nil)))) (by decide +kernel)
private theorem row16199 : Covered 16199 16200 :=
  one (certified_pair (j:=16199) (d:=39) p4199299163 p4199299241 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p1073573 : Nat.Prime 1073573 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (863, 1)]) (.cons p2 (.cons p311 (.cons p863 .nil))) (by decide +kernel)
private theorem p4199817577 : Nat.Prime 4199817577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (163, 1), (1073573, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1073573 .nil)))) (by decide +kernel)
private theorem p50177 : Nat.Prime 50177 :=
  certified_prime (a:=3) (f:=[(2, 10), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1505311 : Nat.Prime 1505311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (50177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p50177 .nil)))) (by decide +kernel)
private theorem p4199817691 : Nat.Prime 4199817691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (1505311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1505311 .nil))))) (by decide +kernel)
private theorem row16200 : Covered 16200 16201 :=
  one (certified_pair (j:=16200) (d:=57) p4199817577 p4199817691 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p61769647 : Nat.Prime 61769647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (109, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p109 (.cons p1657 .nil))))) (by decide +kernel)
private theorem p2100167999 : Nat.Prime 2100167999 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (61769647, 1)]) (.cons p2 (.cons p17 (.cons p61769647 .nil))) (by decide +kernel)
private theorem p4200335999 : Nat.Prime 4200335999 :=
  certified_prime (a:=13) (f:=[(2, 1), (2100167999, 1)]) (.cons p2 (.cons p2100167999 .nil)) (by decide +kernel)
private theorem p4200336197 : Nat.Prime 4200336197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (73, 1), (151, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p73 (.cons p151 (.cons p439 .nil)))))) (by decide +kernel)
private theorem row16201 : Covered 16201 16202 :=
  one (certified_pair (j:=16201) (d:=99) p4200335999 p4200336197 (by decide +kernel))
private theorem p337039 : Nat.Prime 337039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p149 .nil))))) (by decide +kernel)
private theorem p27637199 : Nat.Prime 27637199 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (337039, 1)]) (.cons p2 (.cons p41 (.cons p337039 .nil))) (by decide +kernel)
private theorem p4200854249 : Nat.Prime 4200854249 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (27637199, 1)]) (.cons p2 (.cons p19 (.cons p27637199 .nil))) (by decide +kernel)
private theorem p4200854939 : Nat.Prime 4200854939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (967, 1), (18253, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p967 (.cons p18253 .nil))))) (by decide +kernel)
private theorem row16202 : Covered 16202 16203 :=
  one (certified_pair (j:=16202) (d:=345) p4200854249 p4200854939 (by decide +kernel))
private theorem p4201371901 : Nat.Prime 4201371901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (11, 1), (347, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p347 (.cons p1223 .nil)))))) (by decide +kernel)
private theorem p4201374343 : Nat.Prime 4201374343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (53, 1), (137, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p137 (.cons p797 .nil)))))) (by decide +kernel)
private theorem row16203 : Covered 16203 16204 :=
  one (certified_pair (j:=16203) (d:=1221) p4201371901 p4201374343 (by decide +kernel))
private theorem p108649 : Nat.Prime 108649 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p4201891427 : Nat.Prime 4201891427 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (317, 1), (108649, 1)]) (.cons p2 (.cons p61 (.cons p317 (.cons p108649 .nil)))) (by decide +kernel)
private theorem p11937193 : Nat.Prime 11937193 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (491, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p491 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p4201891937 : Nat.Prime 4201891937 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (11937193, 1)]) (.cons p2 (.cons p11 (.cons p11937193 .nil))) (by decide +kernel)
private theorem row16204 : Covered 16204 16205 :=
  one (certified_pair (j:=16204) (d:=255) p4201891427 p4201891937 (by decide +kernel))
private theorem p420241 : Nat.Prime 420241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p103 .nil))))) (by decide +kernel)
private theorem p4202410001 : Nat.Prime 4202410001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 4), (420241, 1)]) (.cons p2 (.cons p5 (.cons p420241 .nil))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p30341 : Nat.Prime 30341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4202410547 : Nat.Prime 4202410547 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (3011, 1), (30341, 1)]) (.cons p2 (.cons p23 (.cons p3011 (.cons p30341 .nil)))) (by decide +kernel)
private theorem row16205 : Covered 16205 16206 :=
  one (certified_pair (j:=16205) (d:=273) p4202410001 p4202410547 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4202928727 : Nat.Prime 4202928727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (53, 1), (617, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p617 (.cons p691 .nil)))))) (by decide +kernel)
private theorem p4202929069 : Nat.Prime 4202929069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (131, 1), (205663, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p131 (.cons p205663 .nil))))) (by decide +kernel)
private theorem row16206 : Covered 16206 16207 :=
  one (certified_pair (j:=16206) (d:=171) p4202928727 p4202929069 (by decide +kernel))
private theorem p8699 : Nat.Prime 8699 :=
  certified_prime (a:=2) (f:=[(2, 1), (4349, 1)]) (.cons p2 (.cons p4349 .nil)) (by decide +kernel)
private theorem p69593 : Nat.Prime 69593 :=
  certified_prime (a:=3) (f:=[(2, 3), (8699, 1)]) (.cons p2 (.cons p8699 .nil)) (by decide +kernel)
private theorem p139187 : Nat.Prime 139187 :=
  certified_prime (a:=2) (f:=[(2, 1), (69593, 1)]) (.cons p2 (.cons p69593 .nil)) (by decide +kernel)
private theorem p4203447401 : Nat.Prime 4203447401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (151, 1), (139187, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p139187 .nil)))) (by decide +kernel)
private theorem p49853 : Nat.Prime 49853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p99707 : Nat.Prime 99707 :=
  certified_prime (a:=2) (f:=[(2, 1), (49853, 1)]) (.cons p2 (.cons p49853 .nil)) (by decide +kernel)
private theorem p4203447707 : Nat.Prime 4203447707 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (197, 1), (99707, 1)]) (.cons p2 (.cons p107 (.cons p197 (.cons p99707 .nil)))) (by decide +kernel)
private theorem row16207 : Covered 16207 16208 :=
  one (certified_pair (j:=16207) (d:=153) p4203447401 p4203447707 (by decide +kernel))
private theorem p19081 : Nat.Prime 19081 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p114487 : Nat.Prime 114487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19081, 1)]) (.cons p2 (.cons p3 (.cons p19081 .nil))) (by decide +kernel)
private theorem p2060767 : Nat.Prime 2060767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (114487, 1)]) (.cons p2 (.cons p3 (.cons p114487 .nil))) (by decide +kernel)
private theorem p12364603 : Nat.Prime 12364603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2060767, 1)]) (.cons p2 (.cons p3 (.cons p2060767 .nil))) (by decide +kernel)
private theorem p4203965021 : Nat.Prime 4203965021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (12364603, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p12364603 .nil)))) (by decide +kernel)
private theorem p9109 : Nat.Prime 9109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4203967463 : Nat.Prime 4203967463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (79, 1), (127, 1), (9109, 1)]) (.cons p2 (.cons p23 (.cons p79 (.cons p127 (.cons p9109 .nil))))) (by decide +kernel)
private theorem row16208 : Covered 16208 16209 :=
  one (certified_pair (j:=16208) (d:=1221) p4203965021 p4203967463 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4204482991 : Nat.Prime 4204482991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (131, 1), (439, 1), (2437, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p439 (.cons p2437 .nil)))))) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p12081859 : Nat.Prime 12081859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (421, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p4783 .nil)))) (by decide +kernel)
private theorem p4204486933 : Nat.Prime 4204486933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (12081859, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p12081859 .nil)))) (by decide +kernel)
private theorem row16209 : Covered 16209 16210 :=
  one (certified_pair (j:=16209) (d:=1971) p4204482991 p4204486933 (by decide +kernel))
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p310883 : Nat.Prime 310883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (1087, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p4205003459 : Nat.Prime 4205003459 :=
  certified_prime (a:=2) (f:=[(2, 1), (6763, 1), (310883, 1)]) (.cons p2 (.cons p6763 (.cons p310883 .nil))) (by decide +kernel)
private theorem p84127 : Nat.Prime 84127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p4205003969 : Nat.Prime 4205003969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (71, 1), (84127, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p84127 .nil)))) (by decide +kernel)
private theorem row16210 : Covered 16210 16211 :=
  one (certified_pair (j:=16210) (d:=255) p4205003459 p4205003969 (by decide +kernel))
private theorem p7103923 : Nat.Prime 7103923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (73, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p331 .nil))))) (by decide +kernel)
private theorem p4205522417 : Nat.Prime 4205522417 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (7103923, 1)]) (.cons p2 (.cons p37 (.cons p7103923 .nil))) (by decide +kernel)
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p115861 : Nat.Prime 115861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p4205522579 : Nat.Prime 4205522579 :=
  certified_prime (a:=2) (f:=[(2, 1), (18149, 1), (115861, 1)]) (.cons p2 (.cons p18149 (.cons p115861 .nil))) (by decide +kernel)
private theorem row16211 : Covered 16211 16212 :=
  one (certified_pair (j:=16211) (d:=81) p4205522417 p4205522579 (by decide +kernel))
private theorem p4206041251 : Nat.Prime 4206041251 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 4), (31, 1), (97, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p97 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p43812931 : Nat.Prime 43812931 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (47, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p47 (.cons p193 .nil))))))) (by decide +kernel)
private theorem p4206041377 : Nat.Prime 4206041377 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43812931, 1)]) (.cons p2 (.cons p3 (.cons p43812931 .nil))) (by decide +kernel)
private theorem row16212 : Covered 16212 16213 :=
  one (certified_pair (j:=16212) (d:=63) p4206041251 p4206041377 (by decide +kernel))
private theorem p322243 : Nat.Prime 322243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p4206560123 : Nat.Prime 4206560123 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (107, 1), (322243, 1)]) (.cons p2 (.cons p61 (.cons p107 (.cons p322243 .nil)))) (by decide +kernel)
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4206560201 : Nat.Prime 4206560201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (29, 1), (97, 1), (7477, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p97 (.cons p7477 .nil))))) (by decide +kernel)
private theorem row16213 : Covered 16213 16214 :=
  one (certified_pair (j:=16213) (d:=39) p4206560123 p4206560201 (by decide +kernel))
private theorem p37563203 : Nat.Prime 37563203 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (311, 1), (461, 1)]) (.cons p2 (.cons p131 (.cons p311 (.cons p461 .nil)))) (by decide +kernel)
private theorem p75126407 : Nat.Prime 75126407 :=
  certified_prime (a:=5) (f:=[(2, 1), (37563203, 1)]) (.cons p2 (.cons p37563203 .nil)) (by decide +kernel)
private theorem p4207078793 : Nat.Prime 4207078793 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (75126407, 1)]) (.cons p2 (.cons p7 (.cons p75126407 .nil))) (by decide +kernel)
private theorem p49811 : Nat.Prime 49811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p293 .nil)))) (by decide +kernel)
private theorem p99623 : Nat.Prime 99623 :=
  certified_prime (a:=5) (f:=[(2, 1), (49811, 1)]) (.cons p2 (.cons p49811 .nil)) (by decide +kernel)
private theorem p4207079291 : Nat.Prime 4207079291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (103, 1), (99623, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p103 (.cons p99623 .nil))))) (by decide +kernel)
private theorem row16214 : Covered 16214 16215 :=
  one (certified_pair (j:=16214) (d:=249) p4207078793 p4207079291 (by decide +kernel))
private theorem p1001809 : Nat.Prime 1001809 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 4), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p28050653 : Nat.Prime 28050653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1001809, 1)]) (.cons p2 (.cons p7 (.cons p1001809 .nil))) (by decide +kernel)
private theorem p4207597951 : Nat.Prime 4207597951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (28050653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p28050653 .nil)))) (by decide +kernel)
private theorem p4207597957 : Nat.Prime 4207597957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 2), (569, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p569 .nil)))) (by decide +kernel)
private theorem row16215 : Covered 16215 16216 :=
  one (certified_pair (j:=16215) (d:=3) p4207597951 p4207597957 (by decide +kernel))
private theorem p14407 : Nat.Prime 14407 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p835607 : Nat.Prime 835607 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (14407, 1)]) (.cons p2 (.cons p29 (.cons p14407 .nil))) (by decide +kernel)
private theorem p4208116853 : Nat.Prime 4208116853 :=
  certified_prime (a:=2) (f:=[(2, 2), (1259, 1), (835607, 1)]) (.cons p2 (.cons p1259 (.cons p835607 .nil))) (by decide +kernel)
private theorem p210405847 : Nat.Prime 210405847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (227, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p227 (.cons p761 .nil)))))) (by decide +kernel)
private theorem p2104058471 : Nat.Prime 2104058471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (210405847, 1)]) (.cons p2 (.cons p5 (.cons p210405847 .nil))) (by decide +kernel)
private theorem p4208116943 : Nat.Prime 4208116943 :=
  certified_prime (a:=5) (f:=[(2, 1), (2104058471, 1)]) (.cons p2 (.cons p2104058471 .nil)) (by decide +kernel)
private theorem row16216 : Covered 16216 16217 :=
  one (certified_pair (j:=16216) (d:=45) p4208116853 p4208116943 (by decide +kernel))
private theorem p1069267 : Nat.Prime 1069267 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p953 .nil))))) (by decide +kernel)
private theorem p6415603 : Nat.Prime 6415603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1069267, 1)]) (.cons p2 (.cons p3 (.cons p1069267 .nil))) (by decide +kernel)
private theorem p526079447 : Nat.Prime 526079447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (6415603, 1)]) (.cons p2 (.cons p41 (.cons p6415603 .nil))) (by decide +kernel)
private theorem p4208635577 : Nat.Prime 4208635577 :=
  certified_prime (a:=3) (f:=[(2, 3), (526079447, 1)]) (.cons p2 (.cons p526079447 .nil)) (by decide +kernel)
private theorem p39877 : Nat.Prime 39877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p3323 .nil))) (by decide +kernel)
private theorem p239263 : Nat.Prime 239263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (39877, 1)]) (.cons p2 (.cons p3 (.cons p39877 .nil))) (by decide +kernel)
private theorem p4208636171 : Nat.Prime 4208636171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1759, 1), (239263, 1)]) (.cons p2 (.cons p5 (.cons p1759 (.cons p239263 .nil)))) (by decide +kernel)
private theorem row16217 : Covered 16217 16218 :=
  one (certified_pair (j:=16217) (d:=297) p4208635577 p4208636171 (by decide +kernel))
private theorem p4209154633 : Nat.Prime 4209154633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 5), (37, 1), (139, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p139 (.cons p421 .nil))))) (by decide +kernel)
private theorem p4676839 : Nat.Prime 4676839 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (307, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p140305171 : Nat.Prime 140305171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4676839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4676839 .nil)))) (by decide +kernel)
private theorem p4209155131 : Nat.Prime 4209155131 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (140305171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p140305171 .nil)))) (by decide +kernel)
private theorem row16218 : Covered 16218 16219 :=
  one (certified_pair (j:=16218) (d:=249) p4209154633 p4209155131 (by decide +kernel))
private theorem p191348803 : Nat.Prime 191348803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (307, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p307 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p4209673667 : Nat.Prime 4209673667 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (191348803, 1)]) (.cons p2 (.cons p11 (.cons p191348803 .nil))) (by decide +kernel)
private theorem p26237 : Nat.Prime 26237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (937, 1)]) (.cons p2 (.cons p7 (.cons p937 .nil))) (by decide +kernel)
private theorem p4209674177 : Nat.Prime 4209674177 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (109, 1), (26237, 1)]) (.cons p2 (.cons p23 (.cons p109 (.cons p26237 .nil)))) (by decide +kernel)
private theorem row16219 : Covered 16219 16220 :=
  one (certified_pair (j:=16219) (d:=255) p4209673667 p4209674177 (by decide +kernel))
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p2931889 : Nat.Prime 2931889 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (17, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3593 .nil)))) (by decide +kernel)
private theorem p2105096303 : Nat.Prime 2105096303 :=
  certified_prime (a:=5) (f:=[(2, 1), (359, 1), (2931889, 1)]) (.cons p2 (.cons p359 (.cons p2931889 .nil))) (by decide +kernel)
private theorem p4210192607 : Nat.Prime 4210192607 :=
  certified_prime (a:=5) (f:=[(2, 1), (2105096303, 1)]) (.cons p2 (.cons p2105096303 .nil)) (by decide +kernel)
private theorem p1068577 : Nat.Prime 1068577 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11131, 1)]) (.cons p2 (.cons p3 (.cons p11131 .nil))) (by decide +kernel)
private theorem p4210193381 : Nat.Prime 4210193381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (197, 1), (1068577, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p1068577 .nil)))) (by decide +kernel)
private theorem row16220 : Covered 16220 16221 :=
  one (certified_pair (j:=16220) (d:=387) p4210192607 p4210193381 (by decide +kernel))
private theorem p4210711423 : Nat.Prime 4210711423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (223, 1), (397, 1), (7927, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p397 (.cons p7927 .nil))))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p4210712773 : Nat.Prime 4210712773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (6197, 1), (8089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6197 (.cons p8089 .nil))))) (by decide +kernel)
private theorem row16221 : Covered 16221 16222 :=
  one (certified_pair (j:=16221) (d:=675) p4210711423 p4210712773 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p125791 : Nat.Prime 125791 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p599 .nil))))) (by decide +kernel)
private theorem p4211231099 : Nat.Prime 4211231099 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (881, 1), (125791, 1)]) (.cons p2 (.cons p19 (.cons p881 (.cons p125791 .nil)))) (by decide +kernel)
private theorem p618571 : Nat.Prime 618571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p79 .nil))))) (by decide +kernel)
private theorem p4211231369 : Nat.Prime 4211231369 :=
  certified_prime (a:=6) (f:=[(2, 3), (23, 1), (37, 1), (618571, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p618571 .nil)))) (by decide +kernel)
private theorem row16222 : Covered 16222 16223 :=
  one (certified_pair (j:=16222) (d:=135) p4211231099 p4211231369 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p41227 : Nat.Prime 41227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6871, 1)]) (.cons p2 (.cons p3 (.cons p6871 .nil))) (by decide +kernel)
private theorem p4211750321 : Nat.Prime 4211750321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1277, 1), (41227, 1)]) (.cons p2 (.cons p5 (.cons p1277 (.cons p41227 .nil)))) (by decide +kernel)
private theorem p149173 : Nat.Prime 149173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p401 .nil)))) (by decide +kernel)
private theorem p4211750483 : Nat.Prime 4211750483 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (743, 1), (149173, 1)]) (.cons p2 (.cons p19 (.cons p743 (.cons p149173 .nil)))) (by decide +kernel)
private theorem row16223 : Covered 16223 16224 :=
  one (certified_pair (j:=16223) (d:=81) p4211750321 p4211750483 (by decide +kernel))
private theorem p3191113 : Nat.Prime 3191113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p47 .nil))))) (by decide +kernel)
private theorem p4212269161 : Nat.Prime 4212269161 :=
  certified_prime (a:=53) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (3191113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3191113 .nil))))) (by decide +kernel)
private theorem p9000577 : Nat.Prime 9000577 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (13, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p601 .nil)))) (by decide +kernel)
private theorem p702045007 : Nat.Prime 702045007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (9000577, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p9000577 .nil)))) (by decide +kernel)
private theorem p4212270043 : Nat.Prime 4212270043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (702045007, 1)]) (.cons p2 (.cons p3 (.cons p702045007 .nil))) (by decide +kernel)
private theorem row16224 : Covered 16224 16225 :=
  one (certified_pair (j:=16224) (d:=441) p4212269161 p4212270043 (by decide +kernel))
private theorem p181711 : Nat.Prime 181711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p673 .nil)))) (by decide +kernel)
private theorem p13083193 : Nat.Prime 13083193 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (181711, 1)]) (.cons p2 (.cons p3 (.cons p181711 .nil))) (by decide +kernel)
private theorem p4212788147 : Nat.Prime 4212788147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (13083193, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p13083193 .nil)))) (by decide +kernel)
private theorem p692893 : Nat.Prime 692893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p52659869 : Nat.Prime 52659869 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (692893, 1)]) (.cons p2 (.cons p19 (.cons p692893 .nil))) (by decide +kernel)
private theorem p4212789521 : Nat.Prime 4212789521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (52659869, 1)]) (.cons p2 (.cons p5 (.cons p52659869 .nil))) (by decide +kernel)
private theorem row16225 : Covered 16225 16226 :=
  one (certified_pair (j:=16225) (d:=687) p4212788147 p4212789521 (by decide +kernel))
private theorem p101879 : Nat.Prime 101879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p383 .nil)))) (by decide +kernel)
private theorem p2106653963 : Nat.Prime 2106653963 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (211, 1), (101879, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p101879 .nil)))) (by decide +kernel)
private theorem p4213307927 : Nat.Prime 4213307927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2106653963, 1)]) (.cons p2 (.cons p2106653963 .nil)) (by decide +kernel)
private theorem p4213308269 : Nat.Prime 4213308269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (29, 1), (331, 1), (367, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p29 (.cons p331 (.cons p367 .nil)))))) (by decide +kernel)
private theorem row16226 : Covered 16226 16227 :=
  one (certified_pair (j:=16226) (d:=171) p4213307927 p4213308269 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p9891613 : Nat.Prime 9891613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p4213827139 : Nat.Prime 4213827139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (9891613, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p9891613 .nil)))) (by decide +kernel)
private theorem p7315673 : Nat.Prime 7315673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 2), (773, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p773 .nil)))) (by decide +kernel)
private theorem p4213827649 : Nat.Prime 4213827649 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (7315673, 1)]) (.cons p2 (.cons p3 (.cons p7315673 .nil))) (by decide +kernel)
private theorem row16227 : Covered 16227 16228 :=
  one (certified_pair (j:=16227) (d:=255) p4213827139 p4213827649 (by decide +kernel))
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p16223 : Nat.Prime 16223 :=
  certified_prime (a:=5) (f:=[(2, 1), (8111, 1)]) (.cons p2 (.cons p8111 .nil)) (by decide +kernel)
private theorem p15963433 : Nat.Prime 15963433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (16223, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p16223 .nil)))) (by decide +kernel)
private theorem p1053586579 : Nat.Prime 1053586579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (15963433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p15963433 .nil)))) (by decide +kernel)
private theorem p4214346317 : Nat.Prime 4214346317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1053586579, 1)]) (.cons p2 (.cons p1053586579 .nil)) (by decide +kernel)
private theorem p11717 : Nat.Prime 11717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p101 .nil))) (by decide +kernel)
private theorem p16349 : Nat.Prime 16349 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (67, 1)]) (.cons p2 (.cons p61 (.cons p67 .nil))) (by decide +kernel)
private theorem p4214347127 : Nat.Prime 4214347127 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (11717, 1), (16349, 1)]) (.cons p2 (.cons p11 (.cons p11717 (.cons p16349 .nil)))) (by decide +kernel)
private theorem row16228 : Covered 16228 16229 :=
  one (certified_pair (j:=16228) (d:=405) p4214346317 p4214347127 (by decide +kernel))
private theorem p991733 : Nat.Prime 991733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (35419, 1)]) (.cons p2 (.cons p7 (.cons p35419 .nil))) (by decide +kernel)
private theorem p4214865251 : Nat.Prime 4214865251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (17, 1), (991733, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p991733 .nil)))) (by decide +kernel)
private theorem p3212551 : Nat.Prime 3212551 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 2), (11, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p4214866913 : Nat.Prime 4214866913 :=
  certified_prime (a:=3) (f:=[(2, 5), (41, 1), (3212551, 1)]) (.cons p2 (.cons p41 (.cons p3212551 .nil))) (by decide +kernel)
private theorem row16229 : Covered 16229 16230 :=
  one (certified_pair (j:=16229) (d:=831) p4214865251 p4214866913 (by decide +kernel))
private theorem p4215385441 : Nat.Prime 4215385441 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (541, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p541 (.cons p773 .nil)))))) (by decide +kernel)
private theorem p53791 : Nat.Prime 53791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p163 .nil))))) (by decide +kernel)
private theorem p4215385507 : Nat.Prime 4215385507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (353, 1), (53791, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p353 (.cons p53791 .nil))))) (by decide +kernel)
private theorem row16230 : Covered 16230 16231 :=
  one (certified_pair (j:=16230) (d:=33) p4215385441 p4215385507 (by decide +kernel))
private theorem p28703 : Nat.Prime 28703 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (127, 1)]) (.cons p2 (.cons p113 (.cons p127 .nil))) (by decide +kernel)
private theorem p574061 : Nat.Prime 574061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (28703, 1)]) (.cons p2 (.cons p5 (.cons p28703 .nil))) (by decide +kernel)
private theorem p123997177 : Nat.Prime 123997177 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (574061, 1)]) (.cons p2 (.cons p3 (.cons p574061 .nil))) (by decide +kernel)
private theorem p4215904019 : Nat.Prime 4215904019 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (123997177, 1)]) (.cons p2 (.cons p17 (.cons p123997177 .nil))) (by decide +kernel)
private theorem p85717 : Nat.Prime 85717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2381, 1)]) (.cons p2 (.cons p3 (.cons p2381 .nil))) (by decide +kernel)
private theorem p4971587 : Nat.Prime 4971587 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (85717, 1)]) (.cons p2 (.cons p29 (.cons p85717 .nil))) (by decide +kernel)
private theorem p4215905777 : Nat.Prime 4215905777 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (4971587, 1)]) (.cons p2 (.cons p53 (.cons p4971587 .nil))) (by decide +kernel)
private theorem row16231 : Covered 16231 16232 :=
  one (certified_pair (j:=16231) (d:=879) p4215904019 p4215905777 (by decide +kernel))
private theorem p14051 : Nat.Prime 14051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (281, 1)]) (.cons p2 (.cons p5 (.cons p281 .nil))) (by decide +kernel)
private theorem p4216424081 : Nat.Prime 4216424081 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 2), (31, 1), (14051, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p14051 .nil))))) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p44657 : Nat.Prime 44657 :=
  certified_prime (a:=3) (f:=[(2, 4), (2791, 1)]) (.cons p2 (.cons p2791 .nil)) (by decide +kernel)
private theorem p4216424627 : Nat.Prime 4216424627 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2777, 1), (44657, 1)]) (.cons p2 (.cons p17 (.cons p2777 (.cons p44657 .nil)))) (by decide +kernel)
private theorem row16232 : Covered 16232 16233 :=
  one (certified_pair (j:=16232) (d:=273) p4216424081 p4216424627 (by decide +kernel))
private theorem p11467 : Nat.Prime 11467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p61291 : Nat.Prime 61291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4216943383 : Nat.Prime 4216943383 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11467, 1), (61291, 1)]) (.cons p2 (.cons p3 (.cons p11467 (.cons p61291 .nil)))) (by decide +kernel)
private theorem p342841 : Nat.Prime 342841 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (2857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2857 .nil)))) (by decide +kernel)
private theorem p4216944301 : Nat.Prime 4216944301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (41, 1), (342841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p342841 .nil))))) (by decide +kernel)
private theorem row16233 : Covered 16233 16234 :=
  one (certified_pair (j:=16233) (d:=459) p4216943383 p4216944301 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p19963 : Nat.Prime 19963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p4217463233 : Nat.Prime 4217463233 :=
  certified_prime (a:=3) (f:=[(2, 6), (3301, 1), (19963, 1)]) (.cons p2 (.cons p3301 (.cons p19963 .nil))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p16633 : Nat.Prime 16633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p421746349 : Nat.Prime 421746349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2113, 1), (16633, 1)]) (.cons p2 (.cons p3 (.cons p2113 (.cons p16633 .nil)))) (by decide +kernel)
private theorem p4217463491 : Nat.Prime 4217463491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (421746349, 1)]) (.cons p2 (.cons p5 (.cons p421746349 .nil))) (by decide +kernel)
private theorem row16234 : Covered 16234 16235 :=
  one (certified_pair (j:=16234) (d:=129) p4217463233 p4217463491 (by decide +kernel))
private theorem p37993 : Nat.Prime 37993 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p1583 .nil))) (by decide +kernel)
private theorem p162230111 : Nat.Prime 162230111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1), (37993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p37993 .nil))))) (by decide +kernel)
private theorem p4217982887 : Nat.Prime 4217982887 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (162230111, 1)]) (.cons p2 (.cons p13 (.cons p162230111 .nil))) (by decide +kernel)
private theorem p7541 : Nat.Prime 7541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p27967 : Nat.Prime 27967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4217982941 : Nat.Prime 4217982941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7541, 1), (27967, 1)]) (.cons p2 (.cons p5 (.cons p7541 (.cons p27967 .nil)))) (by decide +kernel)
private theorem row16235 : Covered 16235 16236 :=
  one (certified_pair (j:=16235) (d:=27) p4217982887 p4217982941 (by decide +kernel))
private theorem p175727 : Nat.Prime 175727 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (2143, 1)]) (.cons p2 (.cons p41 (.cons p2143 .nil))) (by decide +kernel)
private theorem p4218502363 : Nat.Prime 4218502363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4001, 1), (175727, 1)]) (.cons p2 (.cons p3 (.cons p4001 (.cons p175727 .nil)))) (by decide +kernel)
private theorem p275503 : Nat.Prime 275503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p73 .nil))))) (by decide +kernel)
private theorem p6061067 : Nat.Prime 6061067 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (275503, 1)]) (.cons p2 (.cons p11 (.cons p275503 .nil))) (by decide +kernel)
private theorem p4218502633 : Nat.Prime 4218502633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (29, 1), (6061067, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p6061067 .nil)))) (by decide +kernel)
private theorem row16236 : Covered 16236 16237 :=
  one (certified_pair (j:=16236) (d:=135) p4218502363 p4218502633 (by decide +kernel))
private theorem p4219021337 : Nat.Prime 4219021337 :=
  certified_prime (a:=5) (f:=[(2, 3), (113, 1), (1327, 1), (3517, 1)]) (.cons p2 (.cons p113 (.cons p1327 (.cons p3517 .nil)))) (by decide +kernel)
private theorem p678299 : Nat.Prime 678299 :=
  certified_prime (a:=2) (f:=[(2, 1), (229, 1), (1481, 1)]) (.cons p2 (.cons p229 (.cons p1481 .nil))) (by decide +kernel)
private theorem p1356599 : Nat.Prime 1356599 :=
  certified_prime (a:=23) (f:=[(2, 1), (678299, 1)]) (.cons p2 (.cons p678299 .nil)) (by decide +kernel)
private theorem p4219022891 : Nat.Prime 4219022891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (311, 1), (1356599, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p1356599 .nil)))) (by decide +kernel)
private theorem row16237 : Covered 16237 16238 :=
  one (certified_pair (j:=16237) (d:=777) p4219021337 p4219022891 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p18837239 : Nat.Prime 18837239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (593, 1), (2269, 1)]) (.cons p2 (.cons p7 (.cons p593 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p4219541537 : Nat.Prime 4219541537 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (18837239, 1)]) (.cons p2 (.cons p7 (.cons p18837239 .nil))) (by decide +kernel)
private theorem p605039 : Nat.Prime 605039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (1879, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p4219541987 : Nat.Prime 4219541987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (317, 1), (605039, 1)]) (.cons p2 (.cons p11 (.cons p317 (.cons p605039 .nil)))) (by decide +kernel)
private theorem row16238 : Covered 16238 16239 :=
  one (certified_pair (j:=16238) (d:=225) p4219541537 p4219541987 (by decide +kernel))
private theorem p14851 : Nat.Prime 14851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3801857 : Nat.Prime 3801857 :=
  certified_prime (a:=3) (f:=[(2, 8), (14851, 1)]) (.cons p2 (.cons p14851 .nil)) (by decide +kernel)
private theorem p4220061271 : Nat.Prime 4220061271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (3801857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p3801857 .nil))))) (by decide +kernel)
private theorem p4220061613 : Nat.Prime 4220061613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1), (53, 1), (59, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p53 (.cons p59 (.cons p211 .nil))))))) (by decide +kernel)
private theorem row16239 : Covered 16239 16240 :=
  one (certified_pair (j:=16239) (d:=171) p4220061271 p4220061613 (by decide +kernel))
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p25583 : Nat.Prime 25583 :=
  certified_prime (a:=5) (f:=[(2, 1), (12791, 1)]) (.cons p2 (.cons p12791 .nil)) (by decide +kernel)
private theorem p527572627 : Nat.Prime 527572627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (491, 1), (25583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p491 (.cons p25583 .nil))))) (by decide +kernel)
private theorem p2110290509 : Nat.Prime 2110290509 :=
  certified_prime (a:=2) (f:=[(2, 2), (527572627, 1)]) (.cons p2 (.cons p527572627 .nil)) (by decide +kernel)
private theorem p4220581019 : Nat.Prime 4220581019 :=
  certified_prime (a:=2) (f:=[(2, 1), (2110290509, 1)]) (.cons p2 (.cons p2110290509 .nil)) (by decide +kernel)
private theorem p978799 : Nat.Prime 978799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (4409, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4409 .nil)))) (by decide +kernel)
private theorem p4220581289 : Nat.Prime 4220581289 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (11, 1), (978799, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p978799 .nil)))) (by decide +kernel)
private theorem row16240 : Covered 16240 16241 :=
  one (certified_pair (j:=16240) (d:=135) p4220581019 p4220581289 (by decide +kernel))
private theorem p2110550441 : Nat.Prime 2110550441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (41, 1), (499, 1), (2579, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p499 (.cons p2579 .nil))))) (by decide +kernel)
private theorem p4221100883 : Nat.Prime 4221100883 :=
  certified_prime (a:=2) (f:=[(2, 1), (2110550441, 1)]) (.cons p2 (.cons p2110550441 .nil)) (by decide +kernel)
private theorem p94933 : Nat.Prime 94933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p4221100913 : Nat.Prime 4221100913 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (397, 1), (94933, 1)]) (.cons p2 (.cons p7 (.cons p397 (.cons p94933 .nil)))) (by decide +kernel)
private theorem row16241 : Covered 16241 16242 :=
  one (certified_pair (j:=16241) (d:=15) p4221100883 p4221100913 (by decide +kernel))
private theorem p4221620239 : Nat.Prime 4221620239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (31, 1), (283, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p31 (.cons p283 (.cons p317 .nil))))))) (by decide +kernel)
private theorem p4221621109 : Nat.Prime 4221621109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1), (409, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p409 (.cons p1759 .nil))))) (by decide +kernel)
private theorem row16242 : Covered 16242 16243 :=
  one (certified_pair (j:=16242) (d:=435) p4221620239 p4221621109 (by decide +kernel))
private theorem p26153 : Nat.Prime 26153 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p467 .nil))) (by decide +kernel)
private theorem p2111070161 : Nat.Prime 2111070161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1009, 1), (26153, 1)]) (.cons p2 (.cons p5 (.cons p1009 (.cons p26153 .nil)))) (by decide +kernel)
private theorem p4222140323 : Nat.Prime 4222140323 :=
  certified_prime (a:=2) (f:=[(2, 1), (2111070161, 1)]) (.cons p2 (.cons p2111070161 .nil)) (by decide +kernel)
private theorem p643619 : Nat.Prime 643619 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (47, 1), (167, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p167 .nil)))) (by decide +kernel)
private theorem p4222140641 : Nat.Prime 4222140641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (41, 1), (643619, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p643619 .nil)))) (by decide +kernel)
private theorem row16243 : Covered 16243 16244 :=
  one (certified_pair (j:=16243) (d:=159) p4222140323 p4222140641 (by decide +kernel))
private theorem p98669 : Nat.Prime 98669 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1451, 1)]) (.cons p2 (.cons p17 (.cons p1451 .nil))) (by decide +kernel)
private theorem p197339 : Nat.Prime 197339 :=
  certified_prime (a:=2) (f:=[(2, 1), (98669, 1)]) (.cons p2 (.cons p98669 .nil)) (by decide +kernel)
private theorem p4222659923 : Nat.Prime 4222659923 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (823, 1), (197339, 1)]) (.cons p2 (.cons p13 (.cons p823 (.cons p197339 .nil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p63671 : Nat.Prime 63671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6367, 1)]) (.cons p2 (.cons p5 (.cons p6367 .nil))) (by decide +kernel)
private theorem p4222660721 : Nat.Prime 4222660721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (829, 1), (63671, 1)]) (.cons p2 (.cons p5 (.cons p829 (.cons p63671 .nil)))) (by decide +kernel)
private theorem row16244 : Covered 16244 16245 :=
  one (certified_pair (j:=16244) (d:=399) p4222659923 p4222660721 (by decide +kernel))
private theorem p482759 : Nat.Prime 482759 :=
  certified_prime (a:=7) (f:=[(2, 1), (281, 1), (859, 1)]) (.cons p2 (.cons p281 (.cons p859 .nil))) (by decide +kernel)
private theorem p965519 : Nat.Prime 965519 :=
  certified_prime (a:=7) (f:=[(2, 1), (482759, 1)]) (.cons p2 (.cons p482759 .nil)) (by decide +kernel)
private theorem p4223180107 : Nat.Prime 4223180107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 7), (965519, 1)]) (.cons p2 (.cons p3 (.cons p965519 .nil))) (by decide +kernel)
private theorem p17579 : Nat.Prime 17579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3199379 : Nat.Prime 3199379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (17579, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17579 .nil)))) (by decide +kernel)
private theorem p4223180281 : Nat.Prime 4223180281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (3199379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3199379 .nil))))) (by decide +kernel)
private theorem row16245 : Covered 16245 16246 :=
  one (certified_pair (j:=16245) (d:=87) p4223180107 p4223180281 (by decide +kernel))
private theorem p44809 : Nat.Prime 44809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p1867 .nil))) (by decide +kernel)
private theorem p1344271 : Nat.Prime 1344271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (44809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44809 .nil)))) (by decide +kernel)
private theorem p4223699483 : Nat.Prime 4223699483 :=
  certified_prime (a:=2) (f:=[(2, 1), (1571, 1), (1344271, 1)]) (.cons p2 (.cons p1571 (.cons p1344271 .nil))) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p4223700713 : Nat.Prime 4223700713 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (827, 1), (8291, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p827 (.cons p8291 .nil))))) (by decide +kernel)
private theorem row16246 : Covered 16246 16247 :=
  one (certified_pair (j:=16246) (d:=615) p4223699483 p4223700713 (by decide +kernel))
private theorem p34693 : Nat.Prime 34693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p52802747 : Nat.Prime 52802747 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1), (34693, 1)]) (.cons p2 (.cons p761 (.cons p34693 .nil))) (by decide +kernel)
private theorem p4224219761 : Nat.Prime 4224219761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (52802747, 1)]) (.cons p2 (.cons p5 (.cons p52802747 .nil))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p12957731 : Nat.Prime 12957731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (269, 1), (4817, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p4817 .nil)))) (by decide +kernel)
private theorem p4224220307 : Nat.Prime 4224220307 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (12957731, 1)]) (.cons p2 (.cons p163 (.cons p12957731 .nil))) (by decide +kernel)
private theorem row16247 : Covered 16247 16248 :=
  one (certified_pair (j:=16247) (d:=273) p4224219761 p4224220307 (by decide +kernel))
private theorem p188369 : Nat.Prime 188369 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (193, 1)]) (.cons p2 (.cons p61 (.cons p193 .nil))) (by decide +kernel)
private theorem p4224739933 : Nat.Prime 4224739933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (89, 1), (188369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p188369 .nil))))) (by decide +kernel)
private theorem p11197 : Nat.Prime 11197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p12577 : Nat.Prime 12577 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4224740071 : Nat.Prime 4224740071 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (11197, 1), (12577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11197 (.cons p12577 .nil))))) (by decide +kernel)
private theorem row16248 : Covered 16248 16249 :=
  one (certified_pair (j:=16248) (d:=69) p4224739933 p4224740071 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p4225259681 : Nat.Prime 4225259681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (3251, 1), (8123, 1)]) (.cons p2 (.cons p5 (.cons p3251 (.cons p8123 .nil)))) (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2112630161 : Nat.Prime 2112630161 :=
  certified_prime (a:=17) (f:=[(2, 4), (5, 1), (31, 1), (167, 1), (5101, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p167 (.cons p5101 .nil))))) (by decide +kernel)
private theorem p4225260323 : Nat.Prime 4225260323 :=
  certified_prime (a:=2) (f:=[(2, 1), (2112630161, 1)]) (.cons p2 (.cons p2112630161 .nil)) (by decide +kernel)
private theorem row16249 : Covered 16249 16250 :=
  one (certified_pair (j:=16249) (d:=321) p4225259681 p4225260323 (by decide +kernel))
private theorem p16253 : Nat.Prime 16253 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p4225780001 : Nat.Prime 4225780001 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 4), (13, 1), (16253, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p16253 .nil)))) (by decide +kernel)
private theorem p138251 : Nat.Prime 138251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4225780067 : Nat.Prime 4225780067 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (31, 1), (138251, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p31 (.cons p138251 .nil))))) (by decide +kernel)
private theorem row16250 : Covered 16250 16251 :=
  one (certified_pair (j:=16250) (d:=33) p4225780001 p4225780067 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6311 : Nat.Prime 6311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p631 .nil))) (by decide +kernel)
private theorem p4226299993 : Nat.Prime 4226299993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (71, 1), (131, 1), (6311, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p131 (.cons p6311 .nil))))) (by decide +kernel)
private theorem p1756567 : Nat.Prime 1756567 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 4), (7, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p4226300203 : Nat.Prime 4226300203 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (401, 1), (1756567, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p1756567 .nil)))) (by decide +kernel)
private theorem row16251 : Covered 16251 16252 :=
  one (certified_pair (j:=16251) (d:=105) p4226299993 p4226300203 (by decide +kernel))
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p27061 : Nat.Prime 27061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p4226819957 : Nat.Prime 4226819957 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2297, 1), (27061, 1)]) (.cons p2 (.cons p17 (.cons p2297 (.cons p27061 .nil)))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p4226820431 : Nat.Prime 4226820431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (433, 1), (3769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p433 (.cons p3769 .nil)))))) (by decide +kernel)
private theorem row16252 : Covered 16252 16253 :=
  one (certified_pair (j:=16252) (d:=237) p4226819957 p4226820431 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p135197 : Nat.Prime 135197 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (463, 1)]) (.cons p2 (.cons p73 (.cons p463 .nil))) (by decide +kernel)
private theorem p4227339797 : Nat.Prime 4227339797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7817, 1), (135197, 1)]) (.cons p2 (.cons p7817 (.cons p135197 .nil))) (by decide +kernel)
private theorem p368107 : Nat.Prime 368107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3229 .nil)))) (by decide +kernel)
private theorem p72885187 : Nat.Prime 72885187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (368107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p368107 .nil)))) (by decide +kernel)
private theorem p4227340847 : Nat.Prime 4227340847 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (72885187, 1)]) (.cons p2 (.cons p29 (.cons p72885187 .nil))) (by decide +kernel)
private theorem row16253 : Covered 16253 16254 :=
  one (certified_pair (j:=16253) (d:=525) p4227339797 p4227340847 (by decide +kernel))
private theorem p88301 : Nat.Prime 88301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p529807 : Nat.Prime 529807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (88301, 1)]) (.cons p2 (.cons p3 (.cons p88301 .nil))) (by decide +kernel)
private theorem p4227859861 : Nat.Prime 4227859861 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (529807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p529807 .nil)))))) (by decide +kernel)
private theorem p297067 : Nat.Prime 297067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p643 .nil))))) (by decide +kernel)
private theorem p1188269 : Nat.Prime 1188269 :=
  certified_prime (a:=2) (f:=[(2, 2), (297067, 1)]) (.cons p2 (.cons p297067 .nil)) (by decide +kernel)
private theorem p4227861103 : Nat.Prime 4227861103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1), (1188269, 1)]) (.cons p2 (.cons p3 (.cons p593 (.cons p1188269 .nil)))) (by decide +kernel)
private theorem row16254 : Covered 16254 16255 :=
  one (certified_pair (j:=16254) (d:=621) p4227859861 p4227861103 (by decide +kernel))
private theorem p8456761 : Nat.Prime 8456761 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (13, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p139 .nil))))) (by decide +kernel)
private theorem p84567611 : Nat.Prime 84567611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8456761, 1)]) (.cons p2 (.cons p5 (.cons p8456761 .nil))) (by decide +kernel)
private theorem p4228380551 : Nat.Prime 4228380551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (84567611, 1)]) (.cons p2 (.cons p5 (.cons p84567611 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4228380797 : Nat.Prime 4228380797 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (2141, 1), (3769, 1)]) (.cons p2 (.cons p131 (.cons p2141 (.cons p3769 .nil)))) (by decide +kernel)
private theorem row16255 : Covered 16255 16256 :=
  one (certified_pair (j:=16255) (d:=123) p4228380551 p4228380797 (by decide +kernel))
private theorem p15601 : Nat.Prime 15601 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p135533 : Nat.Prime 135533 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (1093, 1)]) (.cons p2 (.cons p31 (.cons p1093 .nil))) (by decide +kernel)
private theorem p4228900667 : Nat.Prime 4228900667 :=
  certified_prime (a:=2) (f:=[(2, 1), (15601, 1), (135533, 1)]) (.cons p2 (.cons p15601 (.cons p135533 .nil))) (by decide +kernel)
private theorem p4228901129 : Nat.Prime 4228901129 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (83, 1), (131, 1), (797, 1)]) (.cons p2 (.cons p61 (.cons p83 (.cons p131 (.cons p797 .nil))))) (by decide +kernel)
private theorem row16256 : Covered 16256 16257 :=
  one (certified_pair (j:=16256) (d:=231) p4228900667 p4228901129 (by decide +kernel))
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4229421121 : Nat.Prime 4229421121 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 1), (271, 1), (5419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 (.cons p5419 .nil))))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p305021 : Nat.Prime 305021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (101, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p151 .nil)))) (by decide +kernel)
private theorem p4229421187 : Nat.Prime 4229421187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2311, 1), (305021, 1)]) (.cons p2 (.cons p3 (.cons p2311 (.cons p305021 .nil)))) (by decide +kernel)
private theorem row16257 : Covered 16257 16258 :=
  one (certified_pair (j:=16257) (d:=33) p4229421121 p4229421187 (by decide +kernel))
private theorem p306473 : Nat.Prime 306473 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (1321, 1)]) (.cons p2 (.cons p29 (.cons p1321 .nil))) (by decide +kernel)
private theorem p4229940347 : Nat.Prime 4229940347 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (103, 1), (306473, 1)]) (.cons p2 (.cons p67 (.cons p103 (.cons p306473 .nil)))) (by decide +kernel)
private theorem p461381 : Nat.Prime 461381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p59 .nil))))) (by decide +kernel)
private theorem p2768287 : Nat.Prime 2768287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (461381, 1)]) (.cons p2 (.cons p3 (.cons p461381 .nil))) (by decide +kernel)
private theorem p4229942537 : Nat.Prime 4229942537 :=
  certified_prime (a:=3) (f:=[(2, 3), (191, 1), (2768287, 1)]) (.cons p2 (.cons p191 (.cons p2768287 .nil))) (by decide +kernel)
private theorem row16258 : Covered 16258 16259 :=
  one (certified_pair (j:=16258) (d:=1095) p4229940347 p4229942537 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p4230461381 : Nat.Prime 4230461381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (211, 1), (503, 1), (1993, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p503 (.cons p1993 .nil))))) (by decide +kernel)
private theorem p16651 : Nat.Prime 16651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p99907 : Nat.Prime 99907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (16651, 1)]) (.cons p2 (.cons p3 (.cons p16651 .nil))) (by decide +kernel)
private theorem p31570613 : Nat.Prime 31570613 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (99907, 1)]) (.cons p2 (.cons p79 (.cons p99907 .nil))) (by decide +kernel)
private theorem p4230462143 : Nat.Prime 4230462143 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (31570613, 1)]) (.cons p2 (.cons p67 (.cons p31570613 .nil))) (by decide +kernel)
private theorem row16259 : Covered 16259 16260 :=
  one (certified_pair (j:=16259) (d:=381) p4230461381 p4230462143 (by decide +kernel))
private theorem p266099 : Nat.Prime 266099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (83, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p229 .nil)))) (by decide +kernel)
private theorem p532199 : Nat.Prime 532199 :=
  certified_prime (a:=13) (f:=[(2, 1), (266099, 1)]) (.cons p2 (.cons p266099 .nil)) (by decide +kernel)
private theorem p4230982051 : Nat.Prime 4230982051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (53, 1), (532199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p532199 .nil))))) (by decide +kernel)
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p4230982177 : Nat.Prime 4230982177 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (31, 1), (227, 1), (6263, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p227 (.cons p6263 .nil))))) (by decide +kernel)
private theorem row16260 : Covered 16260 16261 :=
  one (certified_pair (j:=16260) (d:=63) p4230982051 p4230982177 (by decide +kernel))
private theorem p410029 : Nat.Prime 410029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (47, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p727 .nil)))) (by decide +kernel)
private theorem p24601741 : Nat.Prime 24601741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (410029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p410029 .nil)))) (by decide +kernel)
private theorem p4231499453 : Nat.Prime 4231499453 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (24601741, 1)]) (.cons p2 (.cons p43 (.cons p24601741 .nil))) (by decide +kernel)
private theorem p532801 : Nat.Prime 532801 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4231505543 : Nat.Prime 4231505543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 2), (532801, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p532801 .nil)))) (by decide +kernel)
private theorem row16261 : Covered 16261 16262 :=
  one (certified_pair (j:=16261) (d:=3045) p4231499453 p4231505543 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p795493 : Nat.Prime 795493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p4232022761 : Nat.Prime 4232022761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (795493, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p795493 .nil))))) (by decide +kernel)
private theorem p33521 : Nat.Prime 33521 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p419 .nil))) (by decide +kernel)
private theorem p67043 : Nat.Prime 67043 :=
  certified_prime (a:=2) (f:=[(2, 1), (33521, 1)]) (.cons p2 (.cons p33521 .nil)) (by decide +kernel)
private theorem p5765699 : Nat.Prime 5765699 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (67043, 1)]) (.cons p2 (.cons p43 (.cons p67043 .nil))) (by decide +kernel)
private theorem p4232023067 : Nat.Prime 4232023067 :=
  certified_prime (a:=2) (f:=[(2, 1), (367, 1), (5765699, 1)]) (.cons p2 (.cons p367 (.cons p5765699 .nil))) (by decide +kernel)
private theorem row16262 : Covered 16262 16263 :=
  one (certified_pair (j:=16262) (d:=153) p4232022761 p4232023067 (by decide +kernel))
private theorem p9803 : Nat.Prime 9803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p4232543281 : Nat.Prime 4232543281 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (257, 1), (9803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p257 (.cons p9803 .nil)))))) (by decide +kernel)
private theorem p19065511 : Nat.Prime 19065511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (241, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 (.cons p293 .nil))))) (by decide +kernel)
private theorem p4232543443 : Nat.Prime 4232543443 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (37, 1), (19065511, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p19065511 .nil)))) (by decide +kernel)
private theorem row16263 : Covered 16263 16264 :=
  one (certified_pair (j:=16263) (d:=81) p4232543281 p4232543443 (by decide +kernel))
private theorem p15787 : Nat.Prime 15787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p7640909 : Nat.Prime 7640909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (15787, 1)]) (.cons p2 (.cons p11 (.cons p15787 .nil))) (by decide +kernel)
private theorem p4233063587 : Nat.Prime 4233063587 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (7640909, 1)]) (.cons p2 (.cons p277 (.cons p7640909 .nil))) (by decide +kernel)
private theorem p78553 : Nat.Prime 78553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p132283253 : Nat.Prime 132283253 :=
  certified_prime (a:=2) (f:=[(2, 2), (421, 1), (78553, 1)]) (.cons p2 (.cons p421 (.cons p78553 .nil))) (by decide +kernel)
private theorem p4233064097 : Nat.Prime 4233064097 :=
  certified_prime (a:=3) (f:=[(2, 5), (132283253, 1)]) (.cons p2 (.cons p132283253 .nil)) (by decide +kernel)
private theorem row16264 : Covered 16264 16265 :=
  one (certified_pair (j:=16264) (d:=255) p4233063587 p4233064097 (by decide +kernel))
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p4233584207 : Nat.Prime 4233584207 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (2833, 1), (7703, 1)]) (.cons p2 (.cons p97 (.cons p2833 (.cons p7703 .nil)))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p132299 : Nat.Prime 132299 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2281, 1)]) (.cons p2 (.cons p29 (.cons p2281 .nil))) (by decide +kernel)
private theorem p264599 : Nat.Prime 264599 :=
  certified_prime (a:=11) (f:=[(2, 1), (132299, 1)]) (.cons p2 (.cons p132299 .nil)) (by decide +kernel)
private theorem p8467169 : Nat.Prime 8467169 :=
  certified_prime (a:=3) (f:=[(2, 5), (264599, 1)]) (.cons p2 (.cons p264599 .nil)) (by decide +kernel)
private theorem p4233584501 : Nat.Prime 4233584501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (8467169, 1)]) (.cons p2 (.cons p5 (.cons p8467169 .nil))) (by decide +kernel)
private theorem row16265 : Covered 16265 16266 :=
  one (certified_pair (j:=16265) (d:=147) p4233584207 p4233584501 (by decide +kernel))
private theorem p31891 : Nat.Prime 31891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p4234104289 : Nat.Prime 4234104289 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (461, 1), (31891, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p31891 .nil)))) (by decide +kernel)
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p17211811 : Nat.Prime 17211811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (7451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p7451 .nil)))))) (by decide +kernel)
private theorem p4234105507 : Nat.Prime 4234105507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (17211811, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p17211811 .nil)))) (by decide +kernel)
private theorem row16266 : Covered 16266 16267 :=
  one (certified_pair (j:=16266) (d:=609) p4234104289 p4234105507 (by decide +kernel))
private theorem p555871 : Nat.Prime 555871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2647 .nil))))) (by decide +kernel)
private theorem p4234625279 : Nat.Prime 4234625279 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (293, 1), (555871, 1)]) (.cons p2 (.cons p13 (.cons p293 (.cons p555871 .nil)))) (by decide +kernel)
private theorem p53611 : Nat.Prime 53611 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1787 .nil)))) (by decide +kernel)
private theorem p4234625669 : Nat.Prime 4234625669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (31, 1), (53611, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p53611 .nil))))) (by decide +kernel)
private theorem row16267 : Covered 16267 16268 :=
  one (certified_pair (j:=16267) (d:=195) p4234625279 p4234625669 (by decide +kernel))
private theorem p529393 : Nat.Prime 529393 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (41, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p269 .nil)))) (by decide +kernel)
private theorem p2117573 : Nat.Prime 2117573 :=
  certified_prime (a:=2) (f:=[(2, 2), (529393, 1)]) (.cons p2 (.cons p529393 .nil)) (by decide +kernel)
private theorem p4235146001 : Nat.Prime 4235146001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (2117573, 1)]) (.cons p2 (.cons p5 (.cons p2117573 .nil))) (by decide +kernel)
private theorem p11257 : Nat.Prime 11257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p112571 : Nat.Prime 112571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11257, 1)]) (.cons p2 (.cons p5 (.cons p11257 .nil))) (by decide +kernel)
private theorem p4235146163 : Nat.Prime 4235146163 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1447, 1), (112571, 1)]) (.cons p2 (.cons p13 (.cons p1447 (.cons p112571 .nil)))) (by decide +kernel)
private theorem row16268 : Covered 16268 16269 :=
  one (certified_pair (j:=16268) (d:=81) p4235146001 p4235146163 (by decide +kernel))
private theorem p19609567 : Nat.Prime 19609567 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (1171, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p1171 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p4235666473 : Nat.Prime 4235666473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (19609567, 1)]) (.cons p2 (.cons p3 (.cons p19609567 .nil))) (by decide +kernel)
private theorem p19333 : Nat.Prime 19333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p4235666971 : Nat.Prime 4235666971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (109, 1), (19333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p109 (.cons p19333 .nil)))))) (by decide +kernel)
private theorem row16269 : Covered 16269 16270 :=
  one (certified_pair (j:=16269) (d:=249) p4235666473 p4235666971 (by decide +kernel))
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p4236187181 : Nat.Prime 4236187181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (29, 1), (53, 1), (7253, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p53 (.cons p7253 .nil)))))) (by decide +kernel)
private theorem p302584829 : Nat.Prime 302584829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (277, 1), (3001, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p277 (.cons p3001 .nil))))) (by decide +kernel)
private theorem p4236187607 : Nat.Prime 4236187607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (302584829, 1)]) (.cons p2 (.cons p7 (.cons p302584829 .nil))) (by decide +kernel)
private theorem row16270 : Covered 16270 16271 :=
  one (certified_pair (j:=16270) (d:=213) p4236187181 p4236187607 (by decide +kernel))
private theorem p192577633 : Nat.Prime 192577633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (17, 1), (29, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p29 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p4236707927 : Nat.Prime 4236707927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (192577633, 1)]) (.cons p2 (.cons p11 (.cons p192577633 .nil))) (by decide +kernel)
private theorem p10979 : Nat.Prime 10979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (499, 1)]) (.cons p2 (.cons p11 (.cons p499 .nil))) (by decide +kernel)
private theorem p4236708269 : Nat.Prime 4236708269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (41, 1), (181, 1), (10979, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p181 (.cons p10979 .nil))))) (by decide +kernel)
private theorem row16271 : Covered 16271 16272 :=
  one (certified_pair (j:=16271) (d:=171) p4236707927 p4236708269 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p429043 : Nat.Prime 429043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (3109, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3109 .nil)))) (by decide +kernel)
private theorem p4237228669 : Nat.Prime 4237228669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (823, 1), (429043, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p429043 .nil)))) (by decide +kernel)
private theorem p23540161 : Nat.Prime 23540161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p235401611 : Nat.Prime 235401611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23540161, 1)]) (.cons p2 (.cons p5 (.cons p23540161 .nil))) (by decide +kernel)
private theorem p4237228999 : Nat.Prime 4237228999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (235401611, 1)]) (.cons p2 (.cons p3 (.cons p235401611 .nil))) (by decide +kernel)
private theorem row16272 : Covered 16272 16273 :=
  one (certified_pair (j:=16272) (d:=165) p4237228669 p4237228999 (by decide +kernel))
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p4237749437 : Nat.Prime 4237749437 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (4547, 1), (12263, 1)]) (.cons p2 (.cons p19 (.cons p4547 (.cons p12263 .nil)))) (by decide +kernel)
private theorem p68521 : Nat.Prime 68521 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p571 .nil)))) (by decide +kernel)
private theorem p4237749767 : Nat.Prime 4237749767 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 2), (107, 1), (68521, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p68521 .nil)))) (by decide +kernel)
private theorem row16273 : Covered 16273 16274 :=
  one (certified_pair (j:=16273) (d:=165) p4237749437 p4237749767 (by decide +kernel))
private theorem p55766699 : Nat.Prime 55766699 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (281, 1), (449, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p281 (.cons p449 .nil))))) (by decide +kernel)
private theorem p111533399 : Nat.Prime 111533399 :=
  certified_prime (a:=17) (f:=[(2, 1), (55766699, 1)]) (.cons p2 (.cons p55766699 .nil)) (by decide +kernel)
private theorem p4238269163 : Nat.Prime 4238269163 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (111533399, 1)]) (.cons p2 (.cons p19 (.cons p111533399 .nil))) (by decide +kernel)
private theorem p4238271641 : Nat.Prime 4238271641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (31, 1), (173, 1), (859, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 (.cons p173 (.cons p859 .nil)))))) (by decide +kernel)
private theorem row16274 : Covered 16274 16275 :=
  one (certified_pair (j:=16274) (d:=1239) p4238269163 p4238271641 (by decide +kernel))
private theorem p4238790877 : Nat.Prime 4238790877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1), (107, 1), (157, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p107 (.cons p157 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p4238791591 : Nat.Prime 4238791591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (71, 1), (113, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 (.cons p113 (.cons p1601 .nil))))))) (by decide +kernel)
private theorem row16275 : Covered 16275 16276 :=
  one (certified_pair (j:=16275) (d:=357) p4238790877 p4238791591 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p30137 : Nat.Prime 30137 :=
  certified_prime (a:=3) (f:=[(2, 3), (3767, 1)]) (.cons p2 (.cons p3767 .nil)) (by decide +kernel)
private theorem p8378087 : Nat.Prime 8378087 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (30137, 1)]) (.cons p2 (.cons p139 (.cons p30137 .nil))) (by decide +kernel)
private theorem p4239312023 : Nat.Prime 4239312023 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (23, 1), (8378087, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p8378087 .nil)))) (by decide +kernel)
private theorem p15313 : Nat.Prime 15313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4239312173 : Nat.Prime 4239312173 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (1033, 1), (15313, 1)]) (.cons p2 (.cons p67 (.cons p1033 (.cons p15313 .nil)))) (by decide +kernel)
private theorem row16276 : Covered 16276 16277 :=
  one (certified_pair (j:=16276) (d:=75) p4239312023 p4239312173 (by decide +kernel))
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p48661 : Nat.Prime 48661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p811 .nil)))) (by decide +kernel)
private theorem p4239832931 : Nat.Prime 4239832931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8713, 1), (48661, 1)]) (.cons p2 (.cons p5 (.cons p8713 (.cons p48661 .nil)))) (by decide +kernel)
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p1238269 : Nat.Prime 1238269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (5431, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5431 .nil)))) (by decide +kernel)
private theorem p4239833057 : Nat.Prime 4239833057 :=
  certified_prime (a:=3) (f:=[(2, 5), (107, 1), (1238269, 1)]) (.cons p2 (.cons p107 (.cons p1238269 .nil))) (by decide +kernel)
private theorem row16277 : Covered 16277 16278 :=
  one (certified_pair (j:=16277) (d:=63) p4239832931 p4239833057 (by decide +kernel))
private theorem p117787597 : Nat.Prime 117787597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (641, 1), (15313, 1)]) (.cons p2 (.cons p3 (.cons p641 (.cons p15313 .nil)))) (by decide +kernel)
private theorem p4240353493 : Nat.Prime 4240353493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (117787597, 1)]) (.cons p2 (.cons p3 (.cons p117787597 .nil))) (by decide +kernel)
private theorem p415721 : Nat.Prime 415721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p547 .nil)))) (by decide +kernel)
private theorem p28269029 : Nat.Prime 28269029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (415721, 1)]) (.cons p2 (.cons p17 (.cons p415721 .nil))) (by decide +kernel)
private theorem p4240354351 : Nat.Prime 4240354351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (28269029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p28269029 .nil)))) (by decide +kernel)
private theorem row16278 : Covered 16278 16279 :=
  one (certified_pair (j:=16278) (d:=429) p4240353493 p4240354351 (by decide +kernel))
private theorem p81555283 : Nat.Prime 81555283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (271, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p5573 .nil)))) (by decide +kernel)
private theorem p4240874717 : Nat.Prime 4240874717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (81555283, 1)]) (.cons p2 (.cons p13 (.cons p81555283 .nil))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p124731619 : Nat.Prime 124731619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (19, 1), (5851, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p5851 .nil)))))) (by decide +kernel)
private theorem p4240875047 : Nat.Prime 4240875047 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (124731619, 1)]) (.cons p2 (.cons p17 (.cons p124731619 .nil))) (by decide +kernel)
private theorem row16279 : Covered 16279 16280 :=
  one (certified_pair (j:=16279) (d:=165) p4240874717 p4240875047 (by decide +kernel))
private theorem p29983 : Nat.Prime 29983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p263 .nil)))) (by decide +kernel)
private theorem p4241395181 : Nat.Prime 4241395181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (643, 1), (29983, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p643 (.cons p29983 .nil))))) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4241396567 : Nat.Prime 4241396567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (2003, 1), (3319, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p2003 (.cons p3319 .nil))))) (by decide +kernel)
private theorem row16280 : Covered 16280 16281 :=
  one (certified_pair (j:=16280) (d:=693) p4241395181 p4241396567 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p4241916799 : Nat.Prime 4241916799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (1213, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p1213 (.cons p1571 .nil)))))) (by decide +kernel)
private theorem p4842371 : Nat.Prime 4842371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (193, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p193 .nil)))) (by decide +kernel)
private theorem p4241916997 : Nat.Prime 4241916997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (4842371, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p4842371 .nil)))) (by decide +kernel)
private theorem row16281 : Covered 16281 16282 :=
  one (certified_pair (j:=16281) (d:=99) p4241916799 p4241916997 (by decide +kernel))
private theorem p273001 : Nat.Prime 273001 :=
  certified_prime (a:=46) (f:=[(2, 3), (3, 1), (5, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p60606223 : Nat.Prime 60606223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (273001, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p273001 .nil)))) (by decide +kernel)
private theorem p4242435611 : Nat.Prime 4242435611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (60606223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p60606223 .nil)))) (by decide +kernel)
private theorem p16759 : Nat.Prime 16759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p31643 : Nat.Prime 31643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1217, 1)]) (.cons p2 (.cons p13 (.cons p1217 .nil))) (by decide +kernel)
private theorem p4242440297 : Nat.Prime 4242440297 :=
  certified_prime (a:=3) (f:=[(2, 3), (16759, 1), (31643, 1)]) (.cons p2 (.cons p16759 (.cons p31643 .nil))) (by decide +kernel)
private theorem row16282 : Covered 16282 16283 :=
  one (certified_pair (j:=16282) (d:=2343) p4242435611 p4242440297 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p127877 : Nat.Prime 127877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4567, 1)]) (.cons p2 (.cons p7 (.cons p4567 .nil))) (by decide +kernel)
private theorem p60613699 : Nat.Prime 60613699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (127877, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p127877 .nil)))) (by decide +kernel)
private theorem p4242958931 : Nat.Prime 4242958931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (60613699, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p60613699 .nil)))) (by decide +kernel)
private theorem p265184947 : Nat.Prime 265184947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (607, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p607 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p4242959153 : Nat.Prime 4242959153 :=
  certified_prime (a:=3) (f:=[(2, 4), (265184947, 1)]) (.cons p2 (.cons p265184947 .nil)) (by decide +kernel)
private theorem row16283 : Covered 16283 16284 :=
  one (certified_pair (j:=16283) (d:=111) p4242958931 p4242959153 (by decide +kernel))
private theorem p3722351 : Nat.Prime 3722351 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (109, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p683 .nil)))) (by decide +kernel)
private theorem p4243480141 : Nat.Prime 4243480141 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (3722351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p3722351 .nil))))) (by decide +kernel)
private theorem p235748899 : Nat.Prime 235748899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (11, 2), (47, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p4243480183 : Nat.Prime 4243480183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (235748899, 1)]) (.cons p2 (.cons p3 (.cons p235748899 .nil))) (by decide +kernel)
private theorem row16284 : Covered 16284 16285 :=
  one (certified_pair (j:=16284) (d:=21) p4243480141 p4243480183 (by decide +kernel))
private theorem p102019 : Nat.Prime 102019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p347 .nil)))) (by decide +kernel)
private theorem p408077 : Nat.Prime 408077 :=
  certified_prime (a:=2) (f:=[(2, 2), (102019, 1)]) (.cons p2 (.cons p102019 .nil)) (by decide +kernel)
private theorem p10610003 : Nat.Prime 10610003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (408077, 1)]) (.cons p2 (.cons p13 (.cons p408077 .nil))) (by decide +kernel)
private theorem p212200061 : Nat.Prime 212200061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (10610003, 1)]) (.cons p2 (.cons p5 (.cons p10610003 .nil))) (by decide +kernel)
private theorem p4244001221 : Nat.Prime 4244001221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (212200061, 1)]) (.cons p2 (.cons p5 (.cons p212200061 .nil))) (by decide +kernel)
private theorem p24571 : Nat.Prime 24571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p2122000703 : Nat.Prime 2122000703 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1489, 1), (24571, 1)]) (.cons p2 (.cons p29 (.cons p1489 (.cons p24571 .nil)))) (by decide +kernel)
private theorem p4244001407 : Nat.Prime 4244001407 :=
  certified_prime (a:=5) (f:=[(2, 1), (2122000703, 1)]) (.cons p2 (.cons p2122000703 .nil)) (by decide +kernel)
private theorem row16285 : Covered 16285 16286 :=
  one (certified_pair (j:=16285) (d:=93) p4244001221 p4244001407 (by decide +kernel))
private theorem p27329 : Nat.Prime 27329 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p4244521649 : Nat.Prime 4244521649 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (571, 1), (27329, 1)]) (.cons p2 (.cons p17 (.cons p571 (.cons p27329 .nil)))) (by decide +kernel)
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p10454491 : Nat.Prime 10454491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (6833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p6833 .nil))))) (by decide +kernel)
private theorem p4244523347 : Nat.Prime 4244523347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (10454491, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p10454491 .nil)))) (by decide +kernel)
private theorem row16286 : Covered 16286 16287 :=
  one (certified_pair (j:=16286) (d:=849) p4244521649 p4244523347 (by decide +kernel))
private theorem p360973 : Nat.Prime 360973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p271 .nil)))) (by decide +kernel)
private theorem p3609731 : Nat.Prime 3609731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (360973, 1)]) (.cons p2 (.cons p5 (.cons p360973 .nil))) (by decide +kernel)
private theorem p4245043657 : Nat.Prime 4245043657 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (3609731, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3609731 .nil)))) (by decide +kernel)
private theorem p14389 : Nat.Prime 14389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4287923 : Nat.Prime 4287923 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (14389, 1)]) (.cons p2 (.cons p149 (.cons p14389 .nil))) (by decide +kernel)
private theorem p4245043771 : Nat.Prime 4245043771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (4287923, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4287923 .nil))))) (by decide +kernel)
private theorem row16287 : Covered 16287 16288 :=
  one (certified_pair (j:=16287) (d:=57) p4245043657 p4245043771 (by decide +kernel))
private theorem p650761 : Nat.Prime 650761 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p2122782383 : Nat.Prime 2122782383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (233, 1), (650761, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p650761 .nil)))) (by decide +kernel)
private theorem p4245564767 : Nat.Prime 4245564767 :=
  certified_prime (a:=5) (f:=[(2, 1), (2122782383, 1)]) (.cons p2 (.cons p2122782383 .nil)) (by decide +kernel)
private theorem p930229 : Nat.Prime 930229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p89 .nil))))) (by decide +kernel)
private theorem p4245565157 : Nat.Prime 4245565157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (163, 1), (930229, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p930229 .nil)))) (by decide +kernel)
private theorem row16288 : Covered 16288 16289 :=
  one (certified_pair (j:=16288) (d:=195) p4245564767 p4245565157 (by decide +kernel))
private theorem p66089 : Nat.Prime 66089 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (751, 1)]) (.cons p2 (.cons p11 (.cons p751 .nil))) (by decide +kernel)
private theorem p1061521519 : Nat.Prime 1061521519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2677, 1), (66089, 1)]) (.cons p2 (.cons p3 (.cons p2677 (.cons p66089 .nil)))) (by decide +kernel)
private theorem p4246086077 : Nat.Prime 4246086077 :=
  certified_prime (a:=2) (f:=[(2, 2), (1061521519, 1)]) (.cons p2 (.cons p1061521519 .nil)) (by decide +kernel)
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p17327 : Nat.Prime 17327 :=
  certified_prime (a:=5) (f:=[(2, 1), (8663, 1)]) (.cons p2 (.cons p8663 .nil)) (by decide +kernel)
private theorem p3881249 : Nat.Prime 3881249 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (17327, 1)]) (.cons p2 (.cons p7 (.cons p17327 .nil))) (by decide +kernel)
private theorem p4246086407 : Nat.Prime 4246086407 :=
  certified_prime (a:=5) (f:=[(2, 1), (547, 1), (3881249, 1)]) (.cons p2 (.cons p547 (.cons p3881249 .nil))) (by decide +kernel)
private theorem row16289 : Covered 16289 16290 :=
  one (certified_pair (j:=16289) (d:=165) p4246086077 p4246086407 (by decide +kernel))
private theorem p9923 : Nat.Prime 9923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (41, 1)]) (.cons p2 (.cons p11 (.cons p41 .nil))) (by decide +kernel)
private theorem p4246607389 : Nat.Prime 4246607389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (1877, 1), (9923, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1877 (.cons p9923 .nil))))) (by decide +kernel)
private theorem p4246607719 : Nat.Prime 4246607719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (41, 1), (59, 1), (5737, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p59 (.cons p5737 .nil)))))) (by decide +kernel)
private theorem row16290 : Covered 16290 16291 :=
  one (certified_pair (j:=16290) (d:=165) p4246607389 p4246607719 (by decide +kernel))
private theorem p511579 : Nat.Prime 511579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p293 .nil)))) (by decide +kernel)
private theorem p4247128859 : Nat.Prime 4247128859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (593, 1), (511579, 1)]) (.cons p2 (.cons p7 (.cons p593 (.cons p511579 .nil)))) (by decide +kernel)
private theorem p296753 : Nat.Prime 296753 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (1091, 1)]) (.cons p2 (.cons p17 (.cons p1091 .nil))) (by decide +kernel)
private theorem p4247128937 : Nat.Prime 4247128937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1789, 1), (296753, 1)]) (.cons p2 (.cons p1789 (.cons p296753 .nil))) (by decide +kernel)
private theorem row16291 : Covered 16291 16292 :=
  one (certified_pair (j:=16291) (d:=39) p4247128859 p4247128937 (by decide +kernel))
private theorem p10861 : Nat.Prime 10861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p92340223 : Nat.Prime 92340223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (109, 1), (10861, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p10861 .nil))))) (by decide +kernel)
private theorem p4247650259 : Nat.Prime 4247650259 :=
  certified_prime (a:=6) (f:=[(2, 1), (23, 1), (92340223, 1)]) (.cons p2 (.cons p23 (.cons p92340223 .nil))) (by decide +kernel)
private theorem p18859 : Nat.Prime 18859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 .nil)))) (by decide +kernel)
private theorem p4247650289 : Nat.Prime 4247650289 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (2011, 1), (18859, 1)]) (.cons p2 (.cons p7 (.cons p2011 (.cons p18859 .nil)))) (by decide +kernel)
private theorem row16292 : Covered 16292 16293 :=
  one (certified_pair (j:=16292) (d:=15) p4247650259 p4247650289 (by decide +kernel))
private theorem p4248171181 : Nat.Prime 4248171181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (31, 1), (67, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p67 (.cons p1033 .nil))))))) (by decide +kernel)
private theorem p732191 : Nat.Prime 732191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (59, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 (.cons p73 .nil))))) (by decide +kernel)
private theorem p4248172183 : Nat.Prime 4248172183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (967, 1), (732191, 1)]) (.cons p2 (.cons p3 (.cons p967 (.cons p732191 .nil)))) (by decide +kernel)
private theorem row16293 : Covered 16293 16294 :=
  one (certified_pair (j:=16293) (d:=501) p4248171181 p4248172183 (by decide +kernel))
private theorem p29851 : Nat.Prime 29851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p4248692831 : Nat.Prime 4248692831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (331, 1), (29851, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p331 (.cons p29851 .nil))))) (by decide +kernel)
private theorem p6863 : Nat.Prime 6863 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p1866737 : Nat.Prime 1866737 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (6863, 1)]) (.cons p2 (.cons p17 (.cons p6863 .nil))) (by decide +kernel)
private theorem p4248693413 : Nat.Prime 4248693413 :=
  certified_prime (a:=2) (f:=[(2, 2), (569, 1), (1866737, 1)]) (.cons p2 (.cons p569 (.cons p1866737 .nil))) (by decide +kernel)
private theorem row16294 : Covered 16294 16295 :=
  one (certified_pair (j:=16294) (d:=291) p4248692831 p4248693413 (by decide +kernel))
private theorem p108089 : Nat.Prime 108089 :=
  certified_prime (a:=6) (f:=[(2, 3), (59, 1), (229, 1)]) (.cons p2 (.cons p59 (.cons p229 .nil))) (by decide +kernel)
private theorem p216179 : Nat.Prime 216179 :=
  certified_prime (a:=2) (f:=[(2, 1), (108089, 1)]) (.cons p2 (.cons p108089 .nil)) (by decide +kernel)
private theorem p1062303607 : Nat.Prime 1062303607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (216179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p216179 .nil))))) (by decide +kernel)
private theorem p4249214429 : Nat.Prime 4249214429 :=
  certified_prime (a:=2) (f:=[(2, 2), (1062303607, 1)]) (.cons p2 (.cons p1062303607 .nil)) (by decide +kernel)
private theorem p18803 : Nat.Prime 18803 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4249214759 : Nat.Prime 4249214759 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 2), (313, 1), (18803, 1)]) (.cons p2 (.cons p19 (.cons p313 (.cons p18803 .nil)))) (by decide +kernel)
private theorem row16295 : Covered 16295 16296 :=
  one (certified_pair (j:=16295) (d:=165) p4249214429 p4249214759 (by decide +kernel))
private theorem p227453 : Nat.Prime 227453 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (563, 1)]) (.cons p2 (.cons p101 (.cons p563 .nil))) (by decide +kernel)
private theorem p1364719 : Nat.Prime 1364719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (227453, 1)]) (.cons p2 (.cons p3 (.cons p227453 .nil))) (by decide +kernel)
private theorem p4249734967 : Nat.Prime 4249734967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (173, 1), (1364719, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p1364719 .nil)))) (by decide +kernel)
private theorem p331907 : Nat.Prime 331907 :=
  certified_prime (a:=2) (f:=[(2, 1), (263, 1), (631, 1)]) (.cons p2 (.cons p263 (.cons p631 .nil))) (by decide +kernel)
private theorem p4249737229 : Nat.Prime 4249737229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (97, 1), (331907, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p331907 .nil))))) (by decide +kernel)
private theorem row16296 : Covered 16296 16297 :=
  one (certified_pair (j:=16296) (d:=1131) p4249734967 p4249737229 (by decide +kernel))
private theorem p4250257481 : Nat.Prime 4250257481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (31, 1), (337, 1), (1453, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p337 (.cons p1453 .nil)))))) (by decide +kernel)
private theorem p19913 : Nat.Prime 19913 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (131, 1)]) (.cons p2 (.cons p19 (.cons p131 .nil))) (by decide +kernel)
private theorem p39827 : Nat.Prime 39827 :=
  certified_prime (a:=2) (f:=[(2, 1), (19913, 1)]) (.cons p2 (.cons p19913 .nil)) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p53359 : Nat.Prime 53359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8893, 1)]) (.cons p2 (.cons p3 (.cons p8893 .nil))) (by decide +kernel)
private theorem p4250257787 : Nat.Prime 4250257787 :=
  certified_prime (a:=2) (f:=[(2, 1), (39827, 1), (53359, 1)]) (.cons p2 (.cons p39827 (.cons p53359 .nil))) (by decide +kernel)
private theorem row16297 : Covered 16297 16298 :=
  one (certified_pair (j:=16297) (d:=153) p4250257481 p4250257787 (by decide +kernel))
private theorem p123677 : Nat.Prime 123677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (631, 1)]) (.cons p2 (.cons p7 (.cons p631 .nil))) (by decide +kernel)
private theorem p4250778491 : Nat.Prime 4250778491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (491, 1), (123677, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p491 (.cons p123677 .nil))))) (by decide +kernel)
private theorem p2372087 : Nat.Prime 2372087 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (11743, 1)]) (.cons p2 (.cons p101 (.cons p11743 .nil))) (by decide +kernel)
private theorem p531347489 : Nat.Prime 531347489 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (2372087, 1)]) (.cons p2 (.cons p7 (.cons p2372087 .nil))) (by decide +kernel)
private theorem p4250779913 : Nat.Prime 4250779913 :=
  certified_prime (a:=3) (f:=[(2, 3), (531347489, 1)]) (.cons p2 (.cons p531347489 .nil)) (by decide +kernel)
private theorem row16298 : Covered 16298 16299 :=
  one (certified_pair (j:=16298) (d:=711) p4250778491 p4250779913 (by decide +kernel))
private theorem p4251300553 : Nat.Prime 4251300553 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 7), (193, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p40031 : Nat.Prime 40031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (4003, 1)]) (.cons p2 (.cons p5 (.cons p4003 .nil))) (by decide +kernel)
private theorem p480373 : Nat.Prime 480373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (40031, 1)]) (.cons p2 (.cons p3 (.cons p40031 .nil))) (by decide +kernel)
private theorem p4251301051 : Nat.Prime 4251301051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (59, 1), (480373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p480373 .nil))))) (by decide +kernel)
private theorem row16299 : Covered 16299 16300 :=
  one (certified_pair (j:=16299) (d:=249) p4251300553 p4251301051 (by decide +kernel))
private theorem p4251822257 : Nat.Prime 4251822257 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (59, 1), (241, 1), (1699, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p241 (.cons p1699 .nil))))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p4251822611 : Nat.Prime 4251822611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (59, 1), (61, 1), (2411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p61 (.cons p2411 .nil)))))) (by decide +kernel)
private theorem row16300 : Covered 16300 16301 :=
  one (certified_pair (j:=16300) (d:=177) p4251822257 p4251822611 (by decide +kernel))
private theorem p240517 : Nat.Prime 240517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2405171 : Nat.Prime 2405171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (240517, 1)]) (.cons p2 (.cons p5 (.cons p240517 .nil))) (by decide +kernel)
private theorem p4810343 : Nat.Prime 4810343 :=
  certified_prime (a:=5) (f:=[(2, 1), (2405171, 1)]) (.cons p2 (.cons p2405171 .nil)) (by decide +kernel)
private theorem p4252343213 : Nat.Prime 4252343213 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (4810343, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p4810343 .nil)))) (by decide +kernel)
private theorem p469561 : Nat.Prime 469561 :=
  certified_prime (a:=38) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p7512977 : Nat.Prime 7512977 :=
  certified_prime (a:=3) (f:=[(2, 4), (469561, 1)]) (.cons p2 (.cons p469561 .nil)) (by decide +kernel)
private theorem p4252344983 : Nat.Prime 4252344983 :=
  certified_prime (a:=5) (f:=[(2, 1), (283, 1), (7512977, 1)]) (.cons p2 (.cons p283 (.cons p7512977 .nil))) (by decide +kernel)
private theorem row16301 : Covered 16301 16302 :=
  one (certified_pair (j:=16301) (d:=885) p4252343213 p4252344983 (by decide +kernel))
private theorem p5670487 : Nat.Prime 5670487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (17, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p71 .nil))))) (by decide +kernel)
private theorem p4252865251 : Nat.Prime 4252865251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (5670487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5670487 .nil)))) (by decide +kernel)
private theorem p12589 : Nat.Prime 12589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p1049 .nil))) (by decide +kernel)
private theorem p4252866337 : Nat.Prime 4252866337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (17, 1), (23, 1), (12589, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p12589 .nil))))) (by decide +kernel)
private theorem row16302 : Covered 16302 16303 :=
  one (certified_pair (j:=16302) (d:=543) p4252865251 p4252866337 (by decide +kernel))
private theorem p4505707 : Nat.Prime 4505707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (73, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p127 .nil)))) (by decide +kernel)
private theorem p531673427 : Nat.Prime 531673427 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (4505707, 1)]) (.cons p2 (.cons p59 (.cons p4505707 .nil))) (by decide +kernel)
private theorem p4253387417 : Nat.Prime 4253387417 :=
  certified_prime (a:=3) (f:=[(2, 3), (531673427, 1)]) (.cons p2 (.cons p531673427 .nil)) (by decide +kernel)
private theorem p34863833 : Nat.Prime 34863833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1321, 1), (3299, 1)]) (.cons p2 (.cons p1321 (.cons p3299 .nil))) (by decide +kernel)
private theorem p4253387627 : Nat.Prime 4253387627 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (34863833, 1)]) (.cons p2 (.cons p61 (.cons p34863833 .nil))) (by decide +kernel)
private theorem row16303 : Covered 16303 16304 :=
  one (certified_pair (j:=16303) (d:=105) p4253387417 p4253387627 (by decide +kernel))
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p4253909141 : Nat.Prime 4253909141 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (13, 2), (193, 1), (6521, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p193 (.cons p6521 .nil))))) (by decide +kernel)
private theorem p14107 : Nat.Prime 14107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p2351 .nil))) (by decide +kernel)
private theorem p4253909423 : Nat.Prime 4253909423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (181, 1), (14107, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p181 (.cons p14107 .nil))))) (by decide +kernel)
private theorem row16304 : Covered 16304 16305 :=
  one (certified_pair (j:=16304) (d:=141) p4253909141 p4253909423 (by decide +kernel))
private theorem p4254430951 : Nat.Prime 4254430951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (199, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p199 (.cons p617 .nil))))))) (by decide +kernel)
private theorem p394367 : Nat.Prime 394367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (1657, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p4254431197 : Nat.Prime 4254431197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (31, 1), (394367, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 (.cons p394367 .nil))))) (by decide +kernel)
private theorem row16305 : Covered 16305 16306 :=
  one (certified_pair (j:=16305) (d:=123) p4254430951 p4254431197 (by decide +kernel))
private theorem p4254952799 : Nat.Prime 4254952799 :=
  certified_prime (a:=11) (f:=[(2, 1), (79, 1), (107, 1), (389, 1), (647, 1)]) (.cons p2 (.cons p79 (.cons p107 (.cons p389 (.cons p647 .nil))))) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p2867219 : Nat.Prime 2867219 :=
  certified_prime (a:=2) (f:=[(2, 1), (457, 1), (3137, 1)]) (.cons p2 (.cons p457 (.cons p3137 .nil))) (by decide +kernel)
private theorem p4254952997 : Nat.Prime 4254952997 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (53, 1), (2867219, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p2867219 .nil)))) (by decide +kernel)
private theorem row16306 : Covered 16306 16307 :=
  one (certified_pair (j:=16306) (d:=99) p4254952799 p4254952997 (by decide +kernel))
private theorem p9671533 : Nat.Prime 9671533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (19, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p251 .nil))))) (by decide +kernel)
private theorem p212773727 : Nat.Prime 212773727 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (9671533, 1)]) (.cons p2 (.cons p11 (.cons p9671533 .nil))) (by decide +kernel)
private theorem p4255474541 : Nat.Prime 4255474541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (212773727, 1)]) (.cons p2 (.cons p5 (.cons p212773727 .nil))) (by decide +kernel)
private theorem p70979 : Nat.Prime 70979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1543, 1)]) (.cons p2 (.cons p23 (.cons p1543 .nil))) (by decide +kernel)
private theorem p4255474967 : Nat.Prime 4255474967 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (967, 1), (70979, 1)]) (.cons p2 (.cons p31 (.cons p967 (.cons p70979 .nil)))) (by decide +kernel)
private theorem row16307 : Covered 16307 16308 :=
  one (certified_pair (j:=16307) (d:=213) p4255474541 p4255474967 (by decide +kernel))
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p4255996321 : Nat.Prime 4255996321 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 1), (1087, 1), (2719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1087 (.cons p2719 .nil))))) (by decide +kernel)
private theorem p11149 : Nat.Prime 11149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p4255996963 : Nat.Prime 4255996963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (149, 1), (11149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p149 (.cons p11149 .nil)))))) (by decide +kernel)
private theorem row16308 : Covered 16308 16309 :=
  one (certified_pair (j:=16308) (d:=321) p4255996321 p4255996963 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p21911 : Nat.Prime 21911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p152018519 : Nat.Prime 152018519 :=
  certified_prime (a:=7) (f:=[(2, 1), (3469, 1), (21911, 1)]) (.cons p2 (.cons p3469 (.cons p21911 .nil))) (by decide +kernel)
private theorem p304037039 : Nat.Prime 304037039 :=
  certified_prime (a:=11) (f:=[(2, 1), (152018519, 1)]) (.cons p2 (.cons p152018519 .nil)) (by decide +kernel)
private theorem p4256518547 : Nat.Prime 4256518547 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (304037039, 1)]) (.cons p2 (.cons p7 (.cons p304037039 .nil))) (by decide +kernel)
private theorem p82721 : Nat.Prime 82721 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p165443 : Nat.Prime 165443 :=
  certified_prime (a:=2) (f:=[(2, 1), (82721, 1)]) (.cons p2 (.cons p82721 .nil)) (by decide +kernel)
private theorem p3970633 : Nat.Prime 3970633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (165443, 1)]) (.cons p2 (.cons p3 (.cons p165443 .nil))) (by decide +kernel)
private theorem p4256518577 : Nat.Prime 4256518577 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (3970633, 1)]) (.cons p2 (.cons p67 (.cons p3970633 .nil))) (by decide +kernel)
private theorem row16309 : Covered 16309 16310 :=
  one (certified_pair (j:=16309) (d:=15) p4256518547 p4256518577 (by decide +kernel))
private theorem p308213 : Nat.Prime 308213 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2657, 1)]) (.cons p2 (.cons p29 (.cons p2657 .nil))) (by decide +kernel)
private theorem p1849279 : Nat.Prime 1849279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (308213, 1)]) (.cons p2 (.cons p3 (.cons p308213 .nil))) (by decide +kernel)
private theorem p4257040259 : Nat.Prime 4257040259 :=
  certified_prime (a:=2) (f:=[(2, 1), (1151, 1), (1849279, 1)]) (.cons p2 (.cons p1151 (.cons p1849279 .nil))) (by decide +kernel)
private theorem p4257040769 : Nat.Prime 4257040769 :=
  certified_prime (a:=3) (f:=[(2, 7), (79, 1), (197, 1), (2137, 1)]) (.cons p2 (.cons p79 (.cons p197 (.cons p2137 .nil)))) (by decide +kernel)
private theorem row16310 : Covered 16310 16311 :=
  one (certified_pair (j:=16310) (d:=255) p4257040259 p4257040769 (by decide +kernel))
private theorem p4257562249 : Nat.Prime 4257562249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (59, 1), (373, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p373 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p799993 : Nat.Prime 799993 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (41, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p271 .nil)))) (by decide +kernel)
private theorem p4257562747 : Nat.Prime 4257562747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (887, 1), (799993, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p799993 .nil)))) (by decide +kernel)
private theorem row16311 : Covered 16311 16312 :=
  one (certified_pair (j:=16311) (d:=249) p4257562249 p4257562747 (by decide +kernel))
private theorem p44171 : Nat.Prime 44171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p631 .nil)))) (by decide +kernel)
private theorem p532260551 : Nat.Prime 532260551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (241, 1), (44171, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p44171 .nil)))) (by decide +kernel)
private theorem p4258084409 : Nat.Prime 4258084409 :=
  certified_prime (a:=3) (f:=[(2, 3), (532260551, 1)]) (.cons p2 (.cons p532260551 .nil)) (by decide +kernel)
private theorem p11579 : Nat.Prime 11579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p183871 : Nat.Prime 183871 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4258084619 : Nat.Prime 4258084619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11579, 1), (183871, 1)]) (.cons p2 (.cons p11579 (.cons p183871 .nil))) (by decide +kernel)
private theorem row16312 : Covered 16312 16313 :=
  one (certified_pair (j:=16312) (d:=105) p4258084409 p4258084619 (by decide +kernel))
private theorem p1542973 : Nat.Prime 1542973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (71, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p9257839 : Nat.Prime 9257839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1542973, 1)]) (.cons p2 (.cons p3 (.cons p1542973 .nil))) (by decide +kernel)
private theorem p4258605941 : Nat.Prime 4258605941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (9257839, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p9257839 .nil)))) (by decide +kernel)
private theorem p275531 : Nat.Prime 275531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p467 .nil)))) (by decide +kernel)
private theorem p92578417 : Nat.Prime 92578417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (275531, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p275531 .nil)))) (by decide +kernel)
private theorem p4258607183 : Nat.Prime 4258607183 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (92578417, 1)]) (.cons p2 (.cons p23 (.cons p92578417 .nil))) (by decide +kernel)
private theorem row16313 : Covered 16313 16314 :=
  one (certified_pair (j:=16313) (d:=621) p4258605941 p4258607183 (by decide +kernel))
private theorem p83591 : Nat.Prime 83591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (643, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p643 .nil)))) (by decide +kernel)
private theorem p4259128633 : Nat.Prime 4259128633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (193, 1), (83591, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p83591 .nil))))) (by decide +kernel)
private theorem p26863 : Nat.Prime 26863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4259128651 : Nat.Prime 4259128651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (151, 1), (26863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p151 (.cons p26863 .nil)))))) (by decide +kernel)
private theorem row16314 : Covered 16314 16315 :=
  one (certified_pair (j:=16314) (d:=9) p4259128633 p4259128651 (by decide +kernel))
private theorem p49199 : Nat.Prime 49199 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (1447, 1)]) (.cons p2 (.cons p17 (.cons p1447 .nil))) (by decide +kernel)
private theorem p425964943 : Nat.Prime 425964943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (37, 1), (49199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p49199 .nil))))) (by decide +kernel)
private theorem p4259649431 : Nat.Prime 4259649431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (425964943, 1)]) (.cons p2 (.cons p5 (.cons p425964943 .nil))) (by decide +kernel)
private theorem p24733 : Nat.Prime 24733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p148399 : Nat.Prime 148399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (24733, 1)]) (.cons p2 (.cons p3 (.cons p24733 .nil))) (by decide +kernel)
private theorem p593597 : Nat.Prime 593597 :=
  certified_prime (a:=2) (f:=[(2, 2), (148399, 1)]) (.cons p2 (.cons p148399 .nil)) (by decide +kernel)
private theorem p1064913019 : Nat.Prime 1064913019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (593597, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p593597 .nil))))) (by decide +kernel)
private theorem p4259652077 : Nat.Prime 4259652077 :=
  certified_prime (a:=2) (f:=[(2, 2), (1064913019, 1)]) (.cons p2 (.cons p1064913019 .nil)) (by decide +kernel)
private theorem row16315 : Covered 16315 16316 :=
  one (certified_pair (j:=16315) (d:=1323) p4259649431 p4259652077 (by decide +kernel))
private theorem p25903 : Nat.Prime 25903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1439, 1)]) (.cons p2 (.cons p3 (.cons p1439 .nil))) (by decide +kernel)
private theorem p103613 : Nat.Prime 103613 :=
  certified_prime (a:=2) (f:=[(2, 2), (25903, 1)]) (.cons p2 (.cons p25903 .nil)) (by decide +kernel)
private theorem p207227 : Nat.Prime 207227 :=
  certified_prime (a:=2) (f:=[(2, 1), (103613, 1)]) (.cons p2 (.cons p103613 .nil)) (by decide +kernel)
private theorem p4260172667 : Nat.Prime 4260172667 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (541, 1), (207227, 1)]) (.cons p2 (.cons p19 (.cons p541 (.cons p207227 .nil)))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p99929 : Nat.Prime 99929 :=
  certified_prime (a:=3) (f:=[(2, 3), (12491, 1)]) (.cons p2 (.cons p12491 .nil)) (by decide +kernel)
private theorem p4260173129 : Nat.Prime 4260173129 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 2), (99929, 1)]) (.cons p2 (.cons p73 (.cons p99929 .nil))) (by decide +kernel)
private theorem row16316 : Covered 16316 16317 :=
  one (certified_pair (j:=16316) (d:=231) p4260172667 p4260173129 (by decide +kernel))
private theorem p4260695041 : Nat.Prime 4260695041 :=
  certified_prime (a:=13) (f:=[(2, 10), (3, 3), (5, 1), (7, 2), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p140617 : Nat.Prime 140617 :=
  certified_prime (a:=43) (f:=[(2, 3), (3, 4), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p710115851 : Nat.Prime 710115851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1), (140617, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p140617 .nil)))) (by decide +kernel)
private theorem p4260695107 : Nat.Prime 4260695107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (710115851, 1)]) (.cons p2 (.cons p3 (.cons p710115851 .nil))) (by decide +kernel)
private theorem row16317 : Covered 16317 16318 :=
  one (certified_pair (j:=16317) (d:=33) p4260695041 p4260695107 (by decide +kernel))
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p4261216523 : Nat.Prime 4261216523 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (3967, 1), (4229, 1)]) (.cons p2 (.cons p127 (.cons p3967 (.cons p4229 .nil)))) (by decide +kernel)
private theorem p54631 : Nat.Prime 54631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 .nil)))) (by decide +kernel)
private theorem p106530451 : Nat.Prime 106530451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (54631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p54631 .nil))))) (by decide +kernel)
private theorem p4261218041 : Nat.Prime 4261218041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (106530451, 1)]) (.cons p2 (.cons p5 (.cons p106530451 .nil))) (by decide +kernel)
private theorem row16318 : Covered 16318 16319 :=
  one (certified_pair (j:=16318) (d:=759) p4261216523 p4261218041 (by decide +kernel))
private theorem p32782609 : Nat.Prime 32782609 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (251, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p907 .nil)))) (by decide +kernel)
private theorem p4261739171 : Nat.Prime 4261739171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (32782609, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p32782609 .nil)))) (by decide +kernel)
private theorem p10244567 : Nat.Prime 10244567 :=
  certified_prime (a:=5) (f:=[(2, 1), (883, 1), (5801, 1)]) (.cons p2 (.cons p883 (.cons p5801 .nil))) (by decide +kernel)
private theorem p4261739873 : Nat.Prime 4261739873 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (10244567, 1)]) (.cons p2 (.cons p13 (.cons p10244567 .nil))) (by decide +kernel)
private theorem row16319 : Covered 16319 16320 :=
  one (certified_pair (j:=16319) (d:=351) p4261739171 p4261739873 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p7893077 : Nat.Prime 7893077 :=
  certified_prime (a:=2) (f:=[(2, 2), (503, 1), (3923, 1)]) (.cons p2 (.cons p503 (.cons p3923 .nil))) (by decide +kernel)
private theorem p4262261581 : Nat.Prime 4262261581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (7893077, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7893077 .nil)))) (by decide +kernel)
private theorem p29599 : Nat.Prime 29599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (4933, 1)]) (.cons p2 (.cons p3 (.cons p4933 .nil))) (by decide +kernel)
private theorem p710377 : Nat.Prime 710377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29599, 1)]) (.cons p2 (.cons p3 (.cons p29599 .nil))) (by decide +kernel)
private theorem p710377001 : Nat.Prime 710377001 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 3), (710377, 1)]) (.cons p2 (.cons p5 (.cons p710377 .nil))) (by decide +kernel)
private theorem p4262262007 : Nat.Prime 4262262007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (710377001, 1)]) (.cons p2 (.cons p3 (.cons p710377001 .nil))) (by decide +kernel)
private theorem row16320 : Covered 16320 16321 :=
  one (certified_pair (j:=16320) (d:=213) p4262261581 p4262262007 (by decide +kernel))
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p2131391981 : Nat.Prime 2131391981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (347, 1), (9907, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p347 (.cons p9907 .nil))))) (by decide +kernel)
private theorem p4262783963 : Nat.Prime 4262783963 :=
  certified_prime (a:=2) (f:=[(2, 1), (2131391981, 1)]) (.cons p2 (.cons p2131391981 .nil)) (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p17471 : Nat.Prime 17471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1747, 1)]) (.cons p2 (.cons p5 (.cons p1747 .nil))) (by decide +kernel)
private theorem p4262784233 : Nat.Prime 4262784233 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (4357, 1), (17471, 1)]) (.cons p2 (.cons p7 (.cons p4357 (.cons p17471 .nil)))) (by decide +kernel)
private theorem row16321 : Covered 16321 16322 :=
  one (certified_pair (j:=16321) (d:=135) p4262783963 p4262784233 (by decide +kernel))
private theorem p38053 : Nat.Prime 38053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p4263305909 : Nat.Prime 4263305909 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (757, 1), (38053, 1)]) (.cons p2 (.cons p37 (.cons p757 (.cons p38053 .nil)))) (by decide +kernel)
private theorem p39397 : Nat.Prime 39397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4263306959 : Nat.Prime 4263306959 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (887, 1), (39397, 1)]) (.cons p2 (.cons p61 (.cons p887 (.cons p39397 .nil)))) (by decide +kernel)
private theorem row16322 : Covered 16322 16323 :=
  one (certified_pair (j:=16322) (d:=525) p4263305909 p4263306959 (by decide +kernel))
private theorem p24504763 : Nat.Prime 24504763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (263, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p263 (.cons p293 .nil))))) (by decide +kernel)
private theorem p4263828763 : Nat.Prime 4263828763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (24504763, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p24504763 .nil)))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p4263828841 : Nat.Prime 4263828841 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (1493, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1493 (.cons p7933 .nil))))) (by decide +kernel)
private theorem row16323 : Covered 16323 16324 :=
  one (certified_pair (j:=16323) (d:=39) p4263828763 p4263828841 (by decide +kernel))
private theorem p11059 : Nat.Prime 11059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p10660877 : Nat.Prime 10660877 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (11059, 1)]) (.cons p2 (.cons p241 (.cons p11059 .nil))) (by decide +kernel)
private theorem p2132175401 : Nat.Prime 2132175401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (10660877, 1)]) (.cons p2 (.cons p5 (.cons p10660877 .nil))) (by decide +kernel)
private theorem p4264350803 : Nat.Prime 4264350803 :=
  certified_prime (a:=2) (f:=[(2, 1), (2132175401, 1)]) (.cons p2 (.cons p2132175401 .nil)) (by decide +kernel)
private theorem p10660879 : Nat.Prime 10660879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (653, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p907 .nil)))) (by decide +kernel)
private theorem p4264351601 : Nat.Prime 4264351601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (10660879, 1)]) (.cons p2 (.cons p5 (.cons p10660879 .nil))) (by decide +kernel)
private theorem row16324 : Covered 16324 16325 :=
  one (certified_pair (j:=16324) (d:=399) p4264350803 p4264351601 (by decide +kernel))
private theorem p4264873427 : Nat.Prime 4264873427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (293, 1), (751, 1), (881, 1)]) (.cons p2 (.cons p11 (.cons p293 (.cons p751 (.cons p881 .nil))))) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4264873841 : Nat.Prime 4264873841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7211, 1), (7393, 1)]) (.cons p2 (.cons p5 (.cons p7211 (.cons p7393 .nil)))) (by decide +kernel)
private theorem row16325 : Covered 16325 16326 :=
  one (certified_pair (j:=16325) (d:=207) p4264873427 p4264873841 (by decide +kernel))
private theorem p4265395507 : Nat.Prime 4265395507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 2), (547, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p547 (.cons p1499 .nil))))) (by decide +kernel)
private theorem p4265396689 : Nat.Prime 4265396689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 2), (277, 1), (6547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 (.cons p6547 .nil))))) (by decide +kernel)
private theorem row16326 : Covered 16326 16327 :=
  one (certified_pair (j:=16326) (d:=591) p4265395507 p4265396689 (by decide +kernel))
private theorem p2045023 : Nat.Prime 2045023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p29 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p4265917979 : Nat.Prime 4265917979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (149, 1), (2045023, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p2045023 .nil)))) (by decide +kernel)
private theorem p31367053 : Nat.Prime 31367053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (757, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p4265919209 : Nat.Prime 4265919209 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31367053, 1)]) (.cons p2 (.cons p17 (.cons p31367053 .nil))) (by decide +kernel)
private theorem row16327 : Covered 16327 16328 :=
  one (certified_pair (j:=16327) (d:=615) p4265917979 p4265919209 (by decide +kernel))
private theorem p23833 : Nat.Prime 23833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p4266440663 : Nat.Prime 4266440663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (79, 1), (103, 1), (23833, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p103 (.cons p23833 .nil))))) (by decide +kernel)
private theorem p4266441581 : Nat.Prime 4266441581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (151, 1), (239, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p151 (.cons p239 (.cons p257 .nil)))))) (by decide +kernel)
private theorem row16328 : Covered 16328 16329 :=
  one (certified_pair (j:=16328) (d:=459) p4266440663 p4266441581 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p202841 : Nat.Prime 202841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p461 .nil)))) (by decide +kernel)
private theorem p4266963277 : Nat.Prime 4266963277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1753, 1), (202841, 1)]) (.cons p2 (.cons p3 (.cons p1753 (.cons p202841 .nil)))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4266964087 : Nat.Prime 4266964087 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (373, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p373 (.cons p2251 .nil)))))) (by decide +kernel)
private theorem row16329 : Covered 16329 16330 :=
  one (certified_pair (j:=16329) (d:=405) p4266963277 p4266964087 (by decide +kernel))
private theorem p493351 : Nat.Prime 493351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p4267486151 : Nat.Prime 4267486151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (173, 1), (493351, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p493351 .nil)))) (by decide +kernel)
private theorem p1066871599 : Nat.Prime 1066871599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (131, 1), (263, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p131 (.cons p263 (.cons p397 .nil)))))) (by decide +kernel)
private theorem p4267486397 : Nat.Prime 4267486397 :=
  certified_prime (a:=2) (f:=[(2, 2), (1066871599, 1)]) (.cons p2 (.cons p1066871599 .nil)) (by decide +kernel)
private theorem row16330 : Covered 16330 16331 :=
  one (certified_pair (j:=16330) (d:=123) p4267486151 p4267486397 (by decide +kernel))
private theorem p4268008229 : Nat.Prime 4268008229 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (19, 1), (61, 1), (127, 1), (659, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p61 (.cons p127 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p85703 : Nat.Prime 85703 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (587, 1)]) (.cons p2 (.cons p73 (.cons p587 .nil))) (by decide +kernel)
private theorem p25710901 : Nat.Prime 25710901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (85703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p85703 .nil)))) (by decide +kernel)
private theorem p4268009567 : Nat.Prime 4268009567 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (25710901, 1)]) (.cons p2 (.cons p83 (.cons p25710901 .nil))) (by decide +kernel)
private theorem row16331 : Covered 16331 16332 :=
  one (certified_pair (j:=16331) (d:=669) p4268008229 p4268009567 (by decide +kernel))
private theorem p2453179 : Nat.Prime 2453179 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p4493 .nil))))) (by decide +kernel)
private theorem p4268531461 : Nat.Prime 4268531461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (2453179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2453179 .nil))))) (by decide +kernel)
private theorem p12143 : Nat.Prime 12143 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (467, 1)]) (.cons p2 (.cons p13 (.cons p467 .nil))) (by decide +kernel)
private theorem p4268531647 : Nat.Prime 4268531647 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (59, 1), (331, 1), (12143, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p331 (.cons p12143 .nil))))) (by decide +kernel)
private theorem row16332 : Covered 16332 16333 :=
  one (certified_pair (j:=16332) (d:=93) p4268531461 p4268531647 (by decide +kernel))
private theorem p59617 : Nat.Prime 59617 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p4269054137 : Nat.Prime 4269054137 :=
  certified_prime (a:=3) (f:=[(2, 3), (8951, 1), (59617, 1)]) (.cons p2 (.cons p8951 (.cons p59617 .nil))) (by decide +kernel)
private theorem p266051 : Nat.Prime 266051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p313 .nil)))) (by decide +kernel)
private theorem p4269054347 : Nat.Prime 4269054347 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (113, 1), (266051, 1)]) (.cons p2 (.cons p71 (.cons p113 (.cons p266051 .nil)))) (by decide +kernel)
private theorem row16333 : Covered 16333 16334 :=
  one (certified_pair (j:=16333) (d:=105) p4269054137 p4269054347 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p52068001 : Nat.Prime 52068001 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 3), (4339, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4339 .nil)))) (by decide +kernel)
private theorem p4269576083 : Nat.Prime 4269576083 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (52068001, 1)]) (.cons p2 (.cons p41 (.cons p52068001 .nil))) (by decide +kernel)
private theorem p4851793 : Nat.Prime 4851793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (11, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p4269577841 : Nat.Prime 4269577841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (4851793, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4851793 .nil)))) (by decide +kernel)
private theorem row16334 : Covered 16334 16335 :=
  one (certified_pair (j:=16334) (d:=879) p4269576083 p4269577841 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p918301 : Nat.Prime 918301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (3061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3061 .nil)))) (by decide +kernel)
private theorem p4270099651 : Nat.Prime 4270099651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (31, 1), (918301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p918301 .nil))))) (by decide +kernel)
private theorem p966961 : Nat.Prime 966961 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p79 .nil))))) (by decide +kernel)
private theorem p4270099777 : Nat.Prime 4270099777 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (23, 1), (966961, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p966961 .nil)))) (by decide +kernel)
private theorem row16335 : Covered 16335 16336 :=
  one (certified_pair (j:=16335) (d:=63) p4270099651 p4270099777 (by decide +kernel))
private theorem p350741 : Nat.Prime 350741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p4270622417 : Nat.Prime 4270622417 :=
  certified_prime (a:=3) (f:=[(2, 4), (761, 1), (350741, 1)]) (.cons p2 (.cons p761 (.cons p350741 .nil))) (by decide +kernel)
private theorem p24264901 : Nat.Prime 24264901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 2), (11, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p2135311289 : Nat.Prime 2135311289 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (24264901, 1)]) (.cons p2 (.cons p11 (.cons p24264901 .nil))) (by decide +kernel)
private theorem p4270622579 : Nat.Prime 4270622579 :=
  certified_prime (a:=2) (f:=[(2, 1), (2135311289, 1)]) (.cons p2 (.cons p2135311289 .nil)) (by decide +kernel)
private theorem row16336 : Covered 16336 16337 :=
  one (certified_pair (j:=16336) (d:=81) p4270622417 p4270622579 (by decide +kernel))
private theorem p53389313 : Nat.Prime 53389313 :=
  certified_prime (a:=3) (f:=[(2, 11), (131, 1), (199, 1)]) (.cons p2 (.cons p131 (.cons p199 .nil))) (by decide +kernel)
private theorem p4271145041 : Nat.Prime 4271145041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53389313, 1)]) (.cons p2 (.cons p5 (.cons p53389313 .nil))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4271145587 : Nat.Prime 4271145587 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (47, 1), (79, 1), (1471, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p47 (.cons p79 (.cons p1471 .nil)))))) (by decide +kernel)
private theorem row16337 : Covered 16337 16338 :=
  one (certified_pair (j:=16337) (d:=273) p4271145041 p4271145587 (by decide +kernel))
private theorem p4271668057 : Nat.Prime 4271668057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (181, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p181 (.cons p2953 .nil))))) (by decide +kernel)
private theorem p1212853 : Nat.Prime 1212853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (53, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p4271668267 : Nat.Prime 4271668267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (587, 1), (1212853, 1)]) (.cons p2 (.cons p3 (.cons p587 (.cons p1212853 .nil)))) (by decide +kernel)
private theorem row16338 : Covered 16338 16339 :=
  one (certified_pair (j:=16338) (d:=105) p4271668057 p4271668267 (by decide +kernel))
private theorem p9929 : Nat.Prime 9929 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p73 .nil))) (by decide +kernel)
private theorem p4272190547 : Nat.Prime 4272190547 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (19, 1), (67, 1), (9929, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p67 (.cons p9929 .nil))))) (by decide +kernel)
private theorem p8867 : Nat.Prime 8867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p30113 : Nat.Prime 30113 :=
  certified_prime (a:=3) (f:=[(2, 5), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p4272191537 : Nat.Prime 4272191537 :=
  certified_prime (a:=3) (f:=[(2, 4), (8867, 1), (30113, 1)]) (.cons p2 (.cons p8867 (.cons p30113 .nil))) (by decide +kernel)
private theorem row16339 : Covered 16339 16340 :=
  one (certified_pair (j:=16339) (d:=495) p4272190547 p4272191537 (by decide +kernel))
private theorem p11867 : Nat.Prime 11867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (349, 1)]) (.cons p2 (.cons p17 (.cons p349 .nil))) (by decide +kernel)
private theorem p4272713351 : Nat.Prime 4272713351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (379, 1), (11867, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p379 (.cons p11867 .nil))))) (by decide +kernel)
private theorem p561313 : Nat.Prime 561313 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (1949, 1)]) (.cons p2 (.cons p3 (.cons p1949 .nil))) (by decide +kernel)
private theorem p4272714557 : Nat.Prime 4272714557 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (173, 1), (561313, 1)]) (.cons p2 (.cons p11 (.cons p173 (.cons p561313 .nil)))) (by decide +kernel)
private theorem row16340 : Covered 16340 16341 :=
  one (certified_pair (j:=16340) (d:=603) p4272713351 p4272714557 (by decide +kernel))
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p4273236577 : Nat.Prime 4273236577 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (389, 1), (5449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 (.cons p5449 .nil))))) (by decide +kernel)
private theorem p914257 : Nat.Prime 914257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p907 .nil)))) (by decide +kernel)
private theorem p4273237219 : Nat.Prime 4273237219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (41, 1), (914257, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p914257 .nil))))) (by decide +kernel)
private theorem row16341 : Covered 16341 16342 :=
  one (certified_pair (j:=16341) (d:=321) p4273236577 p4273237219 (by decide +kernel))
private theorem p8033383 : Nat.Prime 8033383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (103, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p619 .nil))))) (by decide +kernel)
private theorem p4273759757 : Nat.Prime 4273759757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (8033383, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p8033383 .nil)))) (by decide +kernel)
private theorem p4273759991 : Nat.Prime 4273759991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (1789, 1), (4049, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1789 (.cons p4049 .nil))))) (by decide +kernel)
private theorem row16342 : Covered 16342 16343 :=
  one (certified_pair (j:=16342) (d:=117) p4273759757 p4273759991 (by decide +kernel))
private theorem p153277 : Nat.Prime 153277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p241 .nil)))) (by decide +kernel)
private theorem p4274282423 : Nat.Prime 4274282423 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (191, 1), (153277, 1)]) (.cons p2 (.cons p73 (.cons p191 (.cons p153277 .nil)))) (by decide +kernel)
private theorem p258421 : Nat.Prime 258421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (59, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p73 .nil))))) (by decide +kernel)
private theorem p4274283341 : Nat.Prime 4274283341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (827, 1), (258421, 1)]) (.cons p2 (.cons p5 (.cons p827 (.cons p258421 .nil)))) (by decide +kernel)
private theorem row16343 : Covered 16343 16344 :=
  one (certified_pair (j:=16343) (d:=459) p4274282423 p4274283341 (by decide +kernel))
private theorem p77249 : Nat.Prime 77249 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (71, 1)]) (.cons p2 (.cons p17 (.cons p71 .nil))) (by decide +kernel)
private theorem p4274805163 : Nat.Prime 4274805163 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (23, 1), (401, 1), (77249, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p401 (.cons p77249 .nil))))) (by decide +kernel)
private theorem p22447 : Nat.Prime 22447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4274806681 : Nat.Prime 4274806681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (23, 2), (22447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p22447 .nil))))) (by decide +kernel)
private theorem row16344 : Covered 16344 16345 :=
  one (certified_pair (j:=16344) (d:=759) p4274805163 p4274806681 (by decide +kernel))
private theorem p25801 : Nat.Prime 25801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2137664453 : Nat.Prime 2137664453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (269, 1), (25801, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p269 (.cons p25801 .nil))))) (by decide +kernel)
private theorem p4275328907 : Nat.Prime 4275328907 :=
  certified_prime (a:=2) (f:=[(2, 1), (2137664453, 1)]) (.cons p2 (.cons p2137664453 .nil)) (by decide +kernel)
private theorem p4275329081 : Nat.Prime 4275329081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (19, 1), (179, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p179 (.cons p2857 .nil)))))) (by decide +kernel)
private theorem row16345 : Covered 16345 16346 :=
  one (certified_pair (j:=16345) (d:=87) p4275328907 p4275329081 (by decide +kernel))
private theorem p153763 : Nat.Prime 153763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p523 .nil)))) (by decide +kernel)
private theorem p615053 : Nat.Prime 615053 :=
  certified_prime (a:=2) (f:=[(2, 2), (153763, 1)]) (.cons p2 (.cons p153763 .nil)) (by decide +kernel)
private theorem p1230107 : Nat.Prime 1230107 :=
  certified_prime (a:=2) (f:=[(2, 1), (615053, 1)]) (.cons p2 (.cons p615053 .nil)) (by decide +kernel)
private theorem p4275851933 : Nat.Prime 4275851933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (79, 1), (1230107, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p1230107 .nil)))) (by decide +kernel)
private theorem p42169 : Nat.Prime 42169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p4275852263 : Nat.Prime 4275852263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (419, 1), (42169, 1)]) (.cons p2 (.cons p11 (.cons p419 (.cons p42169 .nil)))) (by decide +kernel)
private theorem row16346 : Covered 16346 16347 :=
  one (certified_pair (j:=16346) (d:=165) p4275851933 p4275852263 (by decide +kernel))
private theorem p25301 : Nat.Prime 25301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4276375021 : Nat.Prime 4276375021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (313, 1), (25301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p25301 .nil))))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p16763 : Nat.Prime 16763 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p101818463 : Nat.Prime 101818463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3037, 1), (16763, 1)]) (.cons p2 (.cons p3037 (.cons p16763 .nil))) (by decide +kernel)
private theorem p4276375447 : Nat.Prime 4276375447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (101818463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101818463 .nil)))) (by decide +kernel)
private theorem row16347 : Covered 16347 16348 :=
  one (certified_pair (j:=16347) (d:=213) p4276375021 p4276375447 (by decide +kernel))
private theorem p27749 : Nat.Prime 27749 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (991, 1)]) (.cons p2 (.cons p7 (.cons p991 .nil))) (by decide +kernel)
private theorem p13708007 : Nat.Prime 13708007 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (27749, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p27749 .nil)))) (by decide +kernel)
private theorem p82248043 : Nat.Prime 82248043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13708007, 1)]) (.cons p2 (.cons p3 (.cons p13708007 .nil))) (by decide +kernel)
private theorem p4276898237 : Nat.Prime 4276898237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (82248043, 1)]) (.cons p2 (.cons p13 (.cons p82248043 .nil))) (by decide +kernel)
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p332729 : Nat.Prime 332729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p199 .nil)))) (by decide +kernel)
private theorem p4276898567 : Nat.Prime 4276898567 :=
  certified_prime (a:=5) (f:=[(2, 1), (6427, 1), (332729, 1)]) (.cons p2 (.cons p6427 (.cons p332729 .nil))) (by decide +kernel)
private theorem row16348 : Covered 16348 16349 :=
  one (certified_pair (j:=16348) (d:=165) p4276898237 p4276898567 (by decide +kernel))
private theorem p4277421287 : Nat.Prime 4277421287 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (103, 1), (401, 1), (977, 1)]) (.cons p2 (.cons p53 (.cons p103 (.cons p401 (.cons p977 .nil))))) (by decide +kernel)
private theorem p56923 : Nat.Prime 56923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1069355479 : Nat.Prime 1069355479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (101, 1), (56923, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 (.cons p56923 .nil))))) (by decide +kernel)
private theorem p4277421917 : Nat.Prime 4277421917 :=
  certified_prime (a:=2) (f:=[(2, 2), (1069355479, 1)]) (.cons p2 (.cons p1069355479 .nil)) (by decide +kernel)
private theorem row16349 : Covered 16349 16350 :=
  one (certified_pair (j:=16349) (d:=315) p4277421287 p4277421917 (by decide +kernel))
private theorem p190639 : Nat.Prime 190639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p89 .nil))))) (by decide +kernel)
private theorem p762557 : Nat.Prime 762557 :=
  certified_prime (a:=2) (f:=[(2, 2), (190639, 1)]) (.cons p2 (.cons p190639 .nil)) (by decide +kernel)
private theorem p4277944771 : Nat.Prime 4277944771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (762557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p762557 .nil)))))) (by decide +kernel)
private theorem p1012771 : Nat.Prime 1012771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (11, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p22280963 : Nat.Prime 22280963 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1012771, 1)]) (.cons p2 (.cons p11 (.cons p1012771 .nil))) (by decide +kernel)
private theorem p4277944897 : Nat.Prime 4277944897 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (22280963, 1)]) (.cons p2 (.cons p3 (.cons p22280963 .nil))) (by decide +kernel)
private theorem row16350 : Covered 16350 16351 :=
  one (certified_pair (j:=16350) (d:=63) p4277944771 p4277944897 (by decide +kernel))
private theorem p28549 : Nat.Prime 28549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7479839 : Nat.Prime 7479839 :=
  certified_prime (a:=11) (f:=[(2, 1), (131, 1), (28549, 1)]) (.cons p2 (.cons p131 (.cons p28549 .nil))) (by decide +kernel)
private theorem p4278467909 : Nat.Prime 4278467909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (7479839, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p7479839 .nil)))) (by decide +kernel)
private theorem p77711 : Nat.Prime 77711 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (19, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p409 .nil)))) (by decide +kernel)
private theorem p466267 : Nat.Prime 466267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (77711, 1)]) (.cons p2 (.cons p3 (.cons p77711 .nil))) (by decide +kernel)
private theorem p1865069 : Nat.Prime 1865069 :=
  certified_prime (a:=2) (f:=[(2, 2), (466267, 1)]) (.cons p2 (.cons p466267 .nil)) (by decide +kernel)
private theorem p4278468287 : Nat.Prime 4278468287 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (37, 1), (1865069, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p1865069 .nil)))) (by decide +kernel)
private theorem row16351 : Covered 16351 16352 :=
  one (certified_pair (j:=16351) (d:=189) p4278467909 p4278468287 (by decide +kernel))
private theorem p178291301 : Nat.Prime 178291301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (109, 1), (1487, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p1069747807 : Nat.Prime 1069747807 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (178291301, 1)]) (.cons p2 (.cons p3 (.cons p178291301 .nil))) (by decide +kernel)
private theorem p4278991229 : Nat.Prime 4278991229 :=
  certified_prime (a:=2) (f:=[(2, 2), (1069747807, 1)]) (.cons p2 (.cons p1069747807 .nil)) (by decide +kernel)
private theorem p23857 : Nat.Prime 23857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p112605041 : Nat.Prime 112605041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (59, 1), (23857, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p23857 .nil)))) (by decide +kernel)
private theorem p4278991559 : Nat.Prime 4278991559 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (112605041, 1)]) (.cons p2 (.cons p19 (.cons p112605041 .nil))) (by decide +kernel)
private theorem row16352 : Covered 16352 16353 :=
  one (certified_pair (j:=16352) (d:=165) p4278991229 p4278991559 (by decide +kernel))
private theorem p690467 : Nat.Prime 690467 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (149, 1), (331, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p331 .nil)))) (by decide +kernel)
private theorem p4279514467 : Nat.Prime 4279514467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1), (690467, 1)]) (.cons p2 (.cons p3 (.cons p1033 (.cons p690467 .nil)))) (by decide +kernel)
private theorem p1350857 : Nat.Prime 1350857 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (31, 1), (419, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p419 .nil)))) (by decide +kernel)
private theorem p4279514977 : Nat.Prime 4279514977 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (11, 1), (1350857, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1350857 .nil)))) (by decide +kernel)
private theorem row16353 : Covered 16353 16354 :=
  one (certified_pair (j:=16353) (d:=255) p4279514467 p4279514977 (by decide +kernel))
private theorem p183661 : Nat.Prime 183661 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3061 .nil)))) (by decide +kernel)
private theorem p2203933 : Nat.Prime 2203933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (183661, 1)]) (.cons p2 (.cons p3 (.cons p183661 .nil))) (by decide +kernel)
private theorem p4280037887 : Nat.Prime 4280037887 :=
  certified_prime (a:=5) (f:=[(2, 1), (971, 1), (2203933, 1)]) (.cons p2 (.cons p971 (.cons p2203933 .nil))) (by decide +kernel)
private theorem p397921 : Nat.Prime 397921 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p829 .nil)))) (by decide +kernel)
private theorem p4280038277 : Nat.Prime 4280038277 :=
  certified_prime (a:=2) (f:=[(2, 2), (2689, 1), (397921, 1)]) (.cons p2 (.cons p2689 (.cons p397921 .nil))) (by decide +kernel)
private theorem row16354 : Covered 16354 16355 :=
  one (certified_pair (j:=16354) (d:=195) p4280037887 p4280038277 (by decide +kernel))
private theorem p247603 : Nat.Prime 247603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p2140280333 : Nat.Prime 2140280333 :=
  certified_prime (a:=2) (f:=[(2, 2), (2161, 1), (247603, 1)]) (.cons p2 (.cons p2161 (.cons p247603 .nil))) (by decide +kernel)
private theorem p4280560667 : Nat.Prime 4280560667 :=
  certified_prime (a:=2) (f:=[(2, 1), (2140280333, 1)]) (.cons p2 (.cons p2140280333 .nil)) (by decide +kernel)
private theorem p2488699 : Nat.Prime 2488699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2711 .nil)))) (by decide +kernel)
private theorem p4280562281 : Nat.Prime 4280562281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (2488699, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2488699 .nil)))) (by decide +kernel)
private theorem row16355 : Covered 16355 16356 :=
  one (certified_pair (j:=16355) (d:=807) p4280560667 p4280562281 (by decide +kernel))
private theorem p175829 : Nat.Prime 175829 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (389, 1)]) (.cons p2 (.cons p113 (.cons p389 .nil))) (by decide +kernel)
private theorem p713514083 : Nat.Prime 713514083 :=
  certified_prime (a:=2) (f:=[(2, 1), (2029, 1), (175829, 1)]) (.cons p2 (.cons p2029 (.cons p175829 .nil))) (by decide +kernel)
private theorem p4281084499 : Nat.Prime 4281084499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (713514083, 1)]) (.cons p2 (.cons p3 (.cons p713514083 .nil))) (by decide +kernel)
private theorem p4281085297 : Nat.Prime 4281085297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (37, 1), (71, 1), (11317, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 (.cons p11317 .nil))))) (by decide +kernel)
private theorem row16356 : Covered 16356 16357 :=
  one (certified_pair (j:=16356) (d:=399) p4281084499 p4281085297 (by decide +kernel))
private theorem p24053977 : Nat.Prime 24053977 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (193, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p577 .nil)))) (by decide +kernel)
private theorem p4281607907 : Nat.Prime 4281607907 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (24053977, 1)]) (.cons p2 (.cons p89 (.cons p24053977 .nil))) (by decide +kernel)
private theorem p4281608801 : Nat.Prime 4281608801 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (191, 1), (4003, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p191 (.cons p4003 .nil))))) (by decide +kernel)
private theorem row16357 : Covered 16357 16358 :=
  one (certified_pair (j:=16357) (d:=447) p4281607907 p4281608801 (by decide +kernel))
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p4282131437 : Nat.Prime 4282131437 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (43, 1), (61, 1), (3373, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p61 (.cons p3373 .nil))))) (by decide +kernel)
private theorem p161237 : Nat.Prime 161237 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (233, 1)]) (.cons p2 (.cons p173 (.cons p233 .nil))) (by decide +kernel)
private theorem p4282132247 : Nat.Prime 4282132247 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (271, 1), (161237, 1)]) (.cons p2 (.cons p7 (.cons p271 (.cons p161237 .nil)))) (by decide +kernel)
private theorem row16358 : Covered 16358 16359 :=
  one (certified_pair (j:=16358) (d:=405) p4282131437 p4282132247 (by decide +kernel))
private theorem p1380611 : Nat.Prime 1380611 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p163 .nil))))) (by decide +kernel)
private theorem p4282655323 : Nat.Prime 4282655323 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (47, 1), (1380611, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p1380611 .nil))))) (by decide +kernel)
private theorem p2379253 : Nat.Prime 2379253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (107, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p107 (.cons p109 .nil))))) (by decide +kernel)
private theorem p4282655401 : Nat.Prime 4282655401 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 2), (2379253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2379253 .nil)))) (by decide +kernel)
private theorem row16359 : Covered 16359 16360 :=
  one (certified_pair (j:=16359) (d:=39) p4282655323 p4282655401 (by decide +kernel))
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p38937989 : Nat.Prime 38937989 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (67, 1), (6317, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p6317 .nil)))) (by decide +kernel)
private theorem p4283178791 : Nat.Prime 4283178791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (11, 1), (38937989, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p38937989 .nil)))) (by decide +kernel)
private theorem p386429 : Nat.Prime 386429 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (37, 1), (373, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p373 .nil)))) (by decide +kernel)
private theorem p4283179037 : Nat.Prime 4283179037 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (163, 1), (386429, 1)]) (.cons p2 (.cons p17 (.cons p163 (.cons p386429 .nil)))) (by decide +kernel)
private theorem row16360 : Covered 16360 16361 :=
  one (certified_pair (j:=16360) (d:=123) p4283178791 p4283179037 (by decide +kernel))
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p56891 : Nat.Prime 56891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5689, 1)]) (.cons p2 (.cons p5 (.cons p5689 .nil))) (by decide +kernel)
private theorem p113783 : Nat.Prime 113783 :=
  certified_prime (a:=5) (f:=[(2, 1), (56891, 1)]) (.cons p2 (.cons p56891 .nil)) (by decide +kernel)
private theorem p535462799 : Nat.Prime 535462799 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (181, 1), (113783, 1)]) (.cons p2 (.cons p13 (.cons p181 (.cons p113783 .nil)))) (by decide +kernel)
private theorem p4283702393 : Nat.Prime 4283702393 :=
  certified_prime (a:=3) (f:=[(2, 3), (535462799, 1)]) (.cons p2 (.cons p535462799 .nil)) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p4283702603 : Nat.Prime 4283702603 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (743, 1), (4583, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p743 (.cons p4583 .nil))))) (by decide +kernel)
private theorem row16361 : Covered 16361 16362 :=
  one (certified_pair (j:=16361) (d:=105) p4283702393 p4283702603 (by decide +kernel))
private theorem p29751569 : Nat.Prime 29751569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (19, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p31 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p357018829 : Nat.Prime 357018829 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (29751569, 1)]) (.cons p2 (.cons p3 (.cons p29751569 .nil))) (by decide +kernel)
private theorem p4284225949 : Nat.Prime 4284225949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (357018829, 1)]) (.cons p2 (.cons p3 (.cons p357018829 .nil))) (by decide +kernel)
private theorem p820733 : Nat.Prime 820733 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (811, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p811 .nil)))) (by decide +kernel)
private theorem p238012571 : Nat.Prime 238012571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (820733, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p820733 .nil)))) (by decide +kernel)
private theorem p4284226279 : Nat.Prime 4284226279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (238012571, 1)]) (.cons p2 (.cons p3 (.cons p238012571 .nil))) (by decide +kernel)
private theorem row16362 : Covered 16362 16363 :=
  one (certified_pair (j:=16362) (d:=165) p4284225949 p4284226279 (by decide +kernel))
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p7949 : Nat.Prime 7949 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p4284749471 : Nat.Prime 4284749471 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (2837, 1), (7949, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2837 (.cons p7949 .nil))))) (by decide +kernel)
private theorem p81083 : Nat.Prime 81083 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (571, 1)]) (.cons p2 (.cons p71 (.cons p571 .nil))) (by decide +kernel)
private theorem p4284750053 : Nat.Prime 4284750053 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1201, 1), (81083, 1)]) (.cons p2 (.cons p11 (.cons p1201 (.cons p81083 .nil)))) (by decide +kernel)
private theorem row16363 : Covered 16363 16364 :=
  one (certified_pair (j:=16363) (d:=291) p4284749471 p4284750053 (by decide +kernel))
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p2142636581 : Nat.Prime 2142636581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (29, 1), (71, 1), (7433, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p71 (.cons p7433 .nil)))))) (by decide +kernel)
private theorem p4285273163 : Nat.Prime 4285273163 :=
  certified_prime (a:=2) (f:=[(2, 1), (2142636581, 1)]) (.cons p2 (.cons p2142636581 .nil)) (by decide +kernel)
private theorem p4285273721 : Nat.Prime 4285273721 :=
  certified_prime (a:=19) (f:=[(2, 3), (5, 1), (7, 1), (13, 1), (523, 1), (2251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p523 (.cons p2251 .nil)))))) (by decide +kernel)
private theorem row16364 : Covered 16364 16365 :=
  one (certified_pair (j:=16364) (d:=279) p4285273163 p4285273721 (by decide +kernel))
private theorem p54946117 : Nat.Prime 54946117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (61, 1), (131, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p131 (.cons p191 .nil))))) (by decide +kernel)
private theorem p4285797127 : Nat.Prime 4285797127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (54946117, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p54946117 .nil)))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4285797181 : Nat.Prime 4285797181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (3011, 1), (3389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3011 (.cons p3389 .nil)))))) (by decide +kernel)
private theorem row16365 : Covered 16365 16366 :=
  one (certified_pair (j:=16365) (d:=27) p4285797127 p4285797181 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3156347 : Nat.Prime 3156347 :=
  certified_prime (a:=2) (f:=[(2, 1), (389, 1), (4057, 1)]) (.cons p2 (.cons p389 (.cons p4057 .nil))) (by decide +kernel)
private theorem p4286319227 : Nat.Prime 4286319227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (3156347, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p3156347 .nil)))) (by decide +kernel)
private theorem p85453 : Nat.Prime 85453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7121, 1)]) (.cons p2 (.cons p3 (.cons p7121 .nil))) (by decide +kernel)
private theorem p48708211 : Nat.Prime 48708211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (85453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p85453 .nil))))) (by decide +kernel)
private theorem p4286322569 : Nat.Prime 4286322569 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (48708211, 1)]) (.cons p2 (.cons p11 (.cons p48708211 .nil))) (by decide +kernel)
private theorem row16366 : Covered 16366 16367 :=
  one (certified_pair (j:=16366) (d:=1671) p4286319227 p4286322569 (by decide +kernel))
private theorem p2223467 : Nat.Prime 2223467 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (241, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p659 .nil)))) (by decide +kernel)
private theorem p4286844377 : Nat.Prime 4286844377 :=
  certified_prime (a:=3) (f:=[(2, 3), (241, 1), (2223467, 1)]) (.cons p2 (.cons p241 (.cons p2223467 .nil))) (by decide +kernel)
private theorem p428684497 : Nat.Prime 428684497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (223, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p223 (.cons p1381 .nil))))) (by decide +kernel)
private theorem p4286844971 : Nat.Prime 4286844971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (428684497, 1)]) (.cons p2 (.cons p5 (.cons p428684497 .nil))) (by decide +kernel)
private theorem row16367 : Covered 16367 16368 :=
  one (certified_pair (j:=16367) (d:=297) p4286844377 p4286844971 (by decide +kernel))
private theorem p140551 : Nat.Prime 140551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p937 .nil)))) (by decide +kernel)
private theorem p11525183 : Nat.Prime 11525183 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (140551, 1)]) (.cons p2 (.cons p41 (.cons p140551 .nil))) (by decide +kernel)
private theorem p4287368077 : Nat.Prime 4287368077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (11525183, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p11525183 .nil)))) (by decide +kernel)
private theorem p2089361 : Nat.Prime 2089361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 2), (13, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p37608499 : Nat.Prime 37608499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2089361, 1)]) (.cons p2 (.cons p3 (.cons p2089361 .nil))) (by decide +kernel)
private theorem p4287368887 : Nat.Prime 4287368887 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (37608499, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37608499 .nil)))) (by decide +kernel)
private theorem row16368 : Covered 16368 16369 :=
  one (certified_pair (j:=16368) (d:=405) p4287368077 p4287368887 (by decide +kernel))
private theorem p22129 : Nat.Prime 22129 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p4287892073 : Nat.Prime 4287892073 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (457, 1), (22129, 1)]) (.cons p2 (.cons p53 (.cons p457 (.cons p22129 .nil)))) (by decide +kernel)
private theorem p10369 : Nat.Prime 10369 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4287892571 : Nat.Prime 4287892571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (3181, 1), (10369, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3181 (.cons p10369 .nil))))) (by decide +kernel)
private theorem row16369 : Covered 16369 16370 :=
  one (certified_pair (j:=16369) (d:=249) p4287892073 p4287892571 (by decide +kernel))
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p53381 : Nat.Prime 53381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p157 .nil)))) (by decide +kernel)
private theorem p4288416017 : Nat.Prime 4288416017 :=
  certified_prime (a:=3) (f:=[(2, 4), (5021, 1), (53381, 1)]) (.cons p2 (.cons p5021 (.cons p53381 .nil))) (by decide +kernel)
private theorem p61263091 : Nat.Prime 61263091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p2069 .nil)))))) (by decide +kernel)
private theorem p4288416371 : Nat.Prime 4288416371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (61263091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61263091 .nil)))) (by decide +kernel)
private theorem row16370 : Covered 16370 16371 :=
  one (certified_pair (j:=16370) (d:=177) p4288416017 p4288416371 (by decide +kernel))
private theorem p41903 : Nat.Prime 41903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4288939663 : Nat.Prime 4288939663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2437, 1), (41903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2437 (.cons p41903 .nil))))) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p20341 : Nat.Prime 20341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p4288940533 : Nat.Prime 4288940533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5857, 1), (20341, 1)]) (.cons p2 (.cons p3 (.cons p5857 (.cons p20341 .nil)))) (by decide +kernel)
private theorem row16371 : Covered 16371 16372 :=
  one (certified_pair (j:=16371) (d:=435) p4288939663 p4288940533 (by decide +kernel))
private theorem p101377 : Nat.Prime 101377 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p24938743 : Nat.Prime 24938743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (101377, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p101377 .nil)))) (by decide +kernel)
private theorem p4289463797 : Nat.Prime 4289463797 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (24938743, 1)]) (.cons p2 (.cons p43 (.cons p24938743 .nil))) (by decide +kernel)
private theorem p4713697 : Nat.Prime 4713697 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (13, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p4289464271 : Nat.Prime 4289464271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (4713697, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p4713697 .nil))))) (by decide +kernel)
private theorem row16372 : Covered 16372 16373 :=
  one (certified_pair (j:=16372) (d:=237) p4289463797 p4289464271 (by decide +kernel))
private theorem p56447197 : Nat.Prime 56447197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (487, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p487 (.cons p743 .nil))))) (by decide +kernel)
private theorem p4289986973 : Nat.Prime 4289986973 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (56447197, 1)]) (.cons p2 (.cons p19 (.cons p56447197 .nil))) (by decide +kernel)
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p73421 : Nat.Prime 73421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3671, 1)]) (.cons p2 (.cons p5 (.cons p3671 .nil))) (by decide +kernel)
private theorem p4289989031 : Nat.Prime 4289989031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (5843, 1), (73421, 1)]) (.cons p2 (.cons p5 (.cons p5843 (.cons p73421 .nil)))) (by decide +kernel)
private theorem row16373 : Covered 16373 16374 :=
  one (certified_pair (j:=16373) (d:=1029) p4289986973 p4289989031 (by decide +kernel))
private theorem p4290511861 : Nat.Prime 4290511861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (37, 1), (59, 1), (61, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p59 (.cons p61 (.cons p179 .nil))))))) (by decide +kernel)
private theorem p8863 : Nat.Prime 8863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p904027 : Nat.Prime 904027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (8863, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p8863 .nil)))) (by decide +kernel)
private theorem p4290512143 : Nat.Prime 4290512143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (113, 1), (904027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p904027 .nil))))) (by decide +kernel)
private theorem row16374 : Covered 16374 16375 :=
  one (certified_pair (j:=16374) (d:=141) p4290511861 p4290512143 (by decide +kernel))
private theorem p4291035797 : Nat.Prime 4291035797 :=
  certified_prime (a:=2) (f:=[(2, 2), (191, 1), (2351, 1), (2389, 1)]) (.cons p2 (.cons p191 (.cons p2351 (.cons p2389 .nil)))) (by decide +kernel)
private theorem p2178191 : Nat.Prime 2178191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (29, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p4291036271 : Nat.Prime 4291036271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (197, 1), (2178191, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p2178191 .nil)))) (by decide +kernel)
private theorem row16375 : Covered 16375 16376 :=
  one (certified_pair (j:=16375) (d:=237) p4291035797 p4291036271 (by decide +kernel))
private theorem p16067 : Nat.Prime 16067 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (277, 1)]) (.cons p2 (.cons p29 (.cons p277 .nil))) (by decide +kernel)
private theorem p4291559969 : Nat.Prime 4291559969 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (491, 1), (16067, 1)]) (.cons p2 (.cons p17 (.cons p491 (.cons p16067 .nil)))) (by decide +kernel)
private theorem p15437267 : Nat.Prime 15437267 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (317, 1), (1873, 1)]) (.cons p2 (.cons p13 (.cons p317 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p4291560227 : Nat.Prime 4291560227 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (15437267, 1)]) (.cons p2 (.cons p139 (.cons p15437267 .nil))) (by decide +kernel)
private theorem row16376 : Covered 16376 16377 :=
  one (certified_pair (j:=16376) (d:=129) p4291559969 p4291560227 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4292083909 : Nat.Prime 4292083909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (271, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p271 (.cons p3697 .nil)))))) (by decide +kernel)
private theorem p39581 : Nat.Prime 39581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1979, 1)]) (.cons p2 (.cons p5 (.cons p1979 .nil))) (by decide +kernel)
private theorem p4292084479 : Nat.Prime 4292084479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (53, 1), (39581, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p53 (.cons p39581 .nil)))))) (by decide +kernel)
private theorem row16377 : Covered 16377 16378 :=
  one (certified_pair (j:=16377) (d:=285) p4292083909 p4292084479 (by decide +kernel))
private theorem p6091 : Nat.Prime 6091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p4292607887 : Nat.Prime 4292607887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (709, 1), (6091, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p709 (.cons p6091 .nil))))) (by decide +kernel)
private theorem p1961887 : Nat.Prime 1961887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (4139, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p4139 .nil)))) (by decide +kernel)
private theorem p4292608757 : Nat.Prime 4292608757 :=
  certified_prime (a:=2) (f:=[(2, 2), (547, 1), (1961887, 1)]) (.cons p2 (.cons p547 (.cons p1961887 .nil))) (by decide +kernel)
private theorem row16378 : Covered 16378 16379 :=
  one (certified_pair (j:=16378) (d:=435) p4292607887 p4292608757 (by decide +kernel))
private theorem p147937 : Nat.Prime 147937 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4293131741 : Nat.Prime 4293131741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1), (147937, 1)]) (.cons p2 (.cons p5 (.cons p1451 (.cons p147937 .nil)))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p405089 : Nat.Prime 405089 :=
  certified_prime (a:=3) (f:=[(2, 5), (12659, 1)]) (.cons p2 (.cons p12659 .nil)) (by decide +kernel)
private theorem p4293133223 : Nat.Prime 4293133223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (757, 1), (405089, 1)]) (.cons p2 (.cons p7 (.cons p757 (.cons p405089 .nil)))) (by decide +kernel)
private theorem row16379 : Covered 16379 16380 :=
  one (certified_pair (j:=16379) (d:=741) p4293131741 p4293133223 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p4293656401 : Nat.Prime 4293656401 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (83, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 (.cons p3919 .nil)))))) (by decide +kernel)
private theorem p238536497 : Nat.Prime 238536497 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 3), (23, 1), (487, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p487 .nil)))) (by decide +kernel)
private theorem p4293656947 : Nat.Prime 4293656947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (238536497, 1)]) (.cons p2 (.cons p3 (.cons p238536497 .nil))) (by decide +kernel)
private theorem row16380 : Covered 16380 16381 :=
  one (certified_pair (j:=16380) (d:=273) p4293656401 p4293656947 (by decide +kernel))
private theorem p23251 : Nat.Prime 23251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p306727193 : Nat.Prime 306727193 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (97, 1), (23251, 1)]) (.cons p2 (.cons p17 (.cons p97 (.cons p23251 .nil)))) (by decide +kernel)
private theorem p4294180703 : Nat.Prime 4294180703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (306727193, 1)]) (.cons p2 (.cons p7 (.cons p306727193 .nil))) (by decide +kernel)
private theorem p28729 : Nat.Prime 28729 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 3), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1073545273 : Nat.Prime 1073545273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (173, 1), (28729, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p28729 .nil)))) (by decide +kernel)
private theorem p4294181093 : Nat.Prime 4294181093 :=
  certified_prime (a:=2) (f:=[(2, 2), (1073545273, 1)]) (.cons p2 (.cons p1073545273 .nil)) (by decide +kernel)
private theorem row16381 : Covered 16381 16382 :=
  one (certified_pair (j:=16381) (d:=195) p4294180703 p4294181093 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p797383 : Nat.Prime 797383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p4294704839 : Nat.Prime 4294704839 :=
  certified_prime (a:=17) (f:=[(2, 1), (2693, 1), (797383, 1)]) (.cons p2 (.cons p2693 (.cons p797383 .nil))) (by decide +kernel)
private theorem p94447 : Nat.Prime 94447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p377789 : Nat.Prime 377789 :=
  certified_prime (a:=2) (f:=[(2, 2), (94447, 1)]) (.cons p2 (.cons p94447 .nil)) (by decide +kernel)
private theorem p37023323 : Nat.Prime 37023323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (377789, 1)]) (.cons p2 (.cons p7 (.cons p377789 .nil))) (by decide +kernel)
private theorem p4294705469 : Nat.Prime 4294705469 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (37023323, 1)]) (.cons p2 (.cons p29 (.cons p37023323 .nil))) (by decide +kernel)
private theorem row16382 : Covered 16382 16383 :=
  one (certified_pair (j:=16382) (d:=315) p4294704839 p4294705469 (by decide +kernel))
private theorem p15908257 : Nat.Prime 15908257 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (7, 1), (13, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p607 .nil))))) (by decide +kernel)
private theorem p4295229391 : Nat.Prime 4295229391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (15908257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15908257 .nil)))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p25097 : Nat.Prime 25097 :=
  certified_prime (a:=3) (f:=[(2, 3), (3137, 1)]) (.cons p2 (.cons p3137 .nil)) (by decide +kernel)
private theorem p150583 : Nat.Prime 150583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (25097, 1)]) (.cons p2 (.cons p3 (.cons p25097 .nil))) (by decide +kernel)
private theorem p4295229493 : Nat.Prime 4295229493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (2377, 1), (150583, 1)]) (.cons p2 (.cons p3 (.cons p2377 (.cons p150583 .nil)))) (by decide +kernel)
private theorem row16383 : Covered 16383 16384 :=
  one (certified_pair (j:=16383) (d:=51) p4295229391 p4295229493 (by decide +kernel))

theorem block15872 : Covered 15872 16384 :=
  (join (join (join (join (join (join (join (join (join row15872 row15873) (join row15874 row15875)) (join (join row15876 row15877) (join row15878 row15879))) (join (join (join row15880 row15881) (join row15882 row15883)) (join (join row15884 row15885) (join row15886 row15887)))) (join (join (join (join row15888 row15889) (join row15890 row15891)) (join (join row15892 row15893) (join row15894 row15895))) (join (join (join row15896 row15897) (join row15898 row15899)) (join (join row15900 row15901) (join row15902 row15903))))) (join (join (join (join (join row15904 row15905) (join row15906 row15907)) (join (join row15908 row15909) (join row15910 row15911))) (join (join (join row15912 row15913) (join row15914 row15915)) (join (join row15916 row15917) (join row15918 row15919)))) (join (join (join (join row15920 row15921) (join row15922 row15923)) (join (join row15924 row15925) (join row15926 row15927))) (join (join (join row15928 row15929) (join row15930 row15931)) (join (join row15932 row15933) (join row15934 row15935)))))) (join (join (join (join (join (join row15936 row15937) (join row15938 row15939)) (join (join row15940 row15941) (join row15942 row15943))) (join (join (join row15944 row15945) (join row15946 row15947)) (join (join row15948 row15949) (join row15950 row15951)))) (join (join (join (join row15952 row15953) (join row15954 row15955)) (join (join row15956 row15957) (join row15958 row15959))) (join (join (join row15960 row15961) (join row15962 row15963)) (join (join row15964 row15965) (join row15966 row15967))))) (join (join (join (join (join row15968 row15969) (join row15970 row15971)) (join (join row15972 row15973) (join row15974 row15975))) (join (join (join row15976 row15977) (join row15978 row15979)) (join (join row15980 row15981) (join row15982 row15983)))) (join (join (join (join row15984 row15985) (join row15986 row15987)) (join (join row15988 row15989) (join row15990 row15991))) (join (join (join row15992 row15993) (join row15994 row15995)) (join (join row15996 row15997) (join row15998 row15999))))))) (join (join (join (join (join (join (join row16000 row16001) (join row16002 row16003)) (join (join row16004 row16005) (join row16006 row16007))) (join (join (join row16008 row16009) (join row16010 row16011)) (join (join row16012 row16013) (join row16014 row16015)))) (join (join (join (join row16016 row16017) (join row16018 row16019)) (join (join row16020 row16021) (join row16022 row16023))) (join (join (join row16024 row16025) (join row16026 row16027)) (join (join row16028 row16029) (join row16030 row16031))))) (join (join (join (join (join row16032 row16033) (join row16034 row16035)) (join (join row16036 row16037) (join row16038 row16039))) (join (join (join row16040 row16041) (join row16042 row16043)) (join (join row16044 row16045) (join row16046 row16047)))) (join (join (join (join row16048 row16049) (join row16050 row16051)) (join (join row16052 row16053) (join row16054 row16055))) (join (join (join row16056 row16057) (join row16058 row16059)) (join (join row16060 row16061) (join row16062 row16063)))))) (join (join (join (join (join (join row16064 row16065) (join row16066 row16067)) (join (join row16068 row16069) (join row16070 row16071))) (join (join (join row16072 row16073) (join row16074 row16075)) (join (join row16076 row16077) (join row16078 row16079)))) (join (join (join (join row16080 row16081) (join row16082 row16083)) (join (join row16084 row16085) (join row16086 row16087))) (join (join (join row16088 row16089) (join row16090 row16091)) (join (join row16092 row16093) (join row16094 row16095))))) (join (join (join (join (join row16096 row16097) (join row16098 row16099)) (join (join row16100 row16101) (join row16102 row16103))) (join (join (join row16104 row16105) (join row16106 row16107)) (join (join row16108 row16109) (join row16110 row16111)))) (join (join (join (join row16112 row16113) (join row16114 row16115)) (join (join row16116 row16117) (join row16118 row16119))) (join (join (join row16120 row16121) (join row16122 row16123)) (join (join row16124 row16125) (join row16126 row16127)))))))) (join (join (join (join (join (join (join (join row16128 row16129) (join row16130 row16131)) (join (join row16132 row16133) (join row16134 row16135))) (join (join (join row16136 row16137) (join row16138 row16139)) (join (join row16140 row16141) (join row16142 row16143)))) (join (join (join (join row16144 row16145) (join row16146 row16147)) (join (join row16148 row16149) (join row16150 row16151))) (join (join (join row16152 row16153) (join row16154 row16155)) (join (join row16156 row16157) (join row16158 row16159))))) (join (join (join (join (join row16160 row16161) (join row16162 row16163)) (join (join row16164 row16165) (join row16166 row16167))) (join (join (join row16168 row16169) (join row16170 row16171)) (join (join row16172 row16173) (join row16174 row16175)))) (join (join (join (join row16176 row16177) (join row16178 row16179)) (join (join row16180 row16181) (join row16182 row16183))) (join (join (join row16184 row16185) (join row16186 row16187)) (join (join row16188 row16189) (join row16190 row16191)))))) (join (join (join (join (join (join row16192 row16193) (join row16194 row16195)) (join (join row16196 row16197) (join row16198 row16199))) (join (join (join row16200 row16201) (join row16202 row16203)) (join (join row16204 row16205) (join row16206 row16207)))) (join (join (join (join row16208 row16209) (join row16210 row16211)) (join (join row16212 row16213) (join row16214 row16215))) (join (join (join row16216 row16217) (join row16218 row16219)) (join (join row16220 row16221) (join row16222 row16223))))) (join (join (join (join (join row16224 row16225) (join row16226 row16227)) (join (join row16228 row16229) (join row16230 row16231))) (join (join (join row16232 row16233) (join row16234 row16235)) (join (join row16236 row16237) (join row16238 row16239)))) (join (join (join (join row16240 row16241) (join row16242 row16243)) (join (join row16244 row16245) (join row16246 row16247))) (join (join (join row16248 row16249) (join row16250 row16251)) (join (join row16252 row16253) (join row16254 row16255))))))) (join (join (join (join (join (join (join row16256 row16257) (join row16258 row16259)) (join (join row16260 row16261) (join row16262 row16263))) (join (join (join row16264 row16265) (join row16266 row16267)) (join (join row16268 row16269) (join row16270 row16271)))) (join (join (join (join row16272 row16273) (join row16274 row16275)) (join (join row16276 row16277) (join row16278 row16279))) (join (join (join row16280 row16281) (join row16282 row16283)) (join (join row16284 row16285) (join row16286 row16287))))) (join (join (join (join (join row16288 row16289) (join row16290 row16291)) (join (join row16292 row16293) (join row16294 row16295))) (join (join (join row16296 row16297) (join row16298 row16299)) (join (join row16300 row16301) (join row16302 row16303)))) (join (join (join (join row16304 row16305) (join row16306 row16307)) (join (join row16308 row16309) (join row16310 row16311))) (join (join (join row16312 row16313) (join row16314 row16315)) (join (join row16316 row16317) (join row16318 row16319)))))) (join (join (join (join (join (join row16320 row16321) (join row16322 row16323)) (join (join row16324 row16325) (join row16326 row16327))) (join (join (join row16328 row16329) (join row16330 row16331)) (join (join row16332 row16333) (join row16334 row16335)))) (join (join (join (join row16336 row16337) (join row16338 row16339)) (join (join row16340 row16341) (join row16342 row16343))) (join (join (join row16344 row16345) (join row16346 row16347)) (join (join row16348 row16349) (join row16350 row16351))))) (join (join (join (join (join row16352 row16353) (join row16354 row16355)) (join (join row16356 row16357) (join row16358 row16359))) (join (join (join row16360 row16361) (join row16362 row16363)) (join (join row16364 row16365) (join row16366 row16367)))) (join (join (join (join row16368 row16369) (join row16370 row16371)) (join (join row16372 row16373) (join row16374 row16375))) (join (join (join row16376 row16377) (join row16378 row16379)) (join (join row16380 row16381) (join row16382 row16383)))))))))

end Erdos470PrimePairs.Finite
