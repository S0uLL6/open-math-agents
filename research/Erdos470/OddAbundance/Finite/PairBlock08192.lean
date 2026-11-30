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
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p59443 : Nat.Prime 59443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9907, 1)]) (.cons p2 (.cons p3 (.cons p9907 .nil))) (by decide +kernel)
private theorem p1074135011 : Nat.Prime 1074135011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (139, 1), (59443, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p139 (.cons p59443 .nil))))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p42169 : Nat.Prime 42169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p168677 : Nat.Prime 168677 :=
  certified_prime (a:=2) (f:=[(2, 2), (42169, 1)]) (.cons p2 (.cons p42169 .nil)) (by decide +kernel)
private theorem p1074135137 : Nat.Prime 1074135137 :=
  certified_prime (a:=3) (f:=[(2, 5), (199, 1), (168677, 1)]) (.cons p2 (.cons p199 (.cons p168677 .nil))) (by decide +kernel)
private theorem row8192 : Covered 8192 8193 :=
  one (certified_pair (j:=8192) (d:=63) p1074135011 p1074135137 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p1074396823 : Nat.Prime 1074396823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (521, 1), (11087, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p521 (.cons p11087 .nil))))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1074397741 : Nat.Prime 1074397741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (109, 1), (12637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p109 (.cons p12637 .nil)))))) (by decide +kernel)
private theorem row8193 : Covered 8193 8194 :=
  one (certified_pair (j:=8193) (d:=459) p1074396823 p1074397741 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p26407 : Nat.Prime 26407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p1074659273 : Nat.Prime 1074659273 :=
  certified_prime (a:=3) (f:=[(2, 3), (5087, 1), (26407, 1)]) (.cons p2 (.cons p5087 (.cons p26407 .nil))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1074659771 : Nat.Prime 1074659771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (409, 1), (2551, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p409 (.cons p2551 .nil))))) (by decide +kernel)
private theorem row8194 : Covered 8194 8195 :=
  one (certified_pair (j:=8194) (d:=249) p1074659273 p1074659771 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11617 : Nat.Prime 11617 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1074921011 : Nat.Prime 1074921011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (487, 1), (11617, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p487 (.cons p11617 .nil))))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p1074922577 : Nat.Prime 1074922577 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (239, 1), (3089, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p239 (.cons p3089 .nil))))) (by decide +kernel)
private theorem row8195 : Covered 8195 8196 :=
  one (certified_pair (j:=8195) (d:=783) p1074921011 p1074922577 (by decide +kernel))
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p179917 : Nat.Prime 179917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p47 .nil))))) (by decide +kernel)
private theorem p29866223 : Nat.Prime 29866223 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (179917, 1)]) (.cons p2 (.cons p83 (.cons p179917 .nil))) (by decide +kernel)
private theorem p1075184029 : Nat.Prime 1075184029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (29866223, 1)]) (.cons p2 (.cons p3 (.cons p29866223 .nil))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p28571 : Nat.Prime 28571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p2857 .nil))) (by decide +kernel)
private theorem p3657089 : Nat.Prime 3657089 :=
  certified_prime (a:=3) (f:=[(2, 7), (28571, 1)]) (.cons p2 (.cons p28571 .nil)) (by decide +kernel)
private theorem p1075184167 : Nat.Prime 1075184167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (3657089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3657089 .nil)))) (by decide +kernel)
private theorem row8196 : Covered 8196 8197 :=
  one (certified_pair (j:=8196) (d:=69) p1075184029 p1075184167 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p20753 : Nat.Prime 20753 :=
  certified_prime (a:=3) (f:=[(2, 4), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p41507 : Nat.Prime 41507 :=
  certified_prime (a:=2) (f:=[(2, 1), (20753, 1)]) (.cons p2 (.cons p20753 .nil)) (by decide +kernel)
private theorem p1075446371 : Nat.Prime 1075446371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2591, 1), (41507, 1)]) (.cons p2 (.cons p5 (.cons p2591 (.cons p41507 .nil)))) (by decide +kernel)
private theorem p70309 : Nat.Prime 70309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p33607703 : Nat.Prime 33607703 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (70309, 1)]) (.cons p2 (.cons p239 (.cons p70309 .nil))) (by decide +kernel)
private theorem p1075446497 : Nat.Prime 1075446497 :=
  certified_prime (a:=3) (f:=[(2, 5), (33607703, 1)]) (.cons p2 (.cons p33607703 .nil)) (by decide +kernel)
private theorem row8197 : Covered 8197 8198 :=
  one (certified_pair (j:=8197) (d:=63) p1075446371 p1075446497 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p63863 : Nat.Prime 63863 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (863, 1)]) (.cons p2 (.cons p37 (.cons p863 .nil))) (by decide +kernel)
private theorem p1075708373 : Nat.Prime 1075708373 :=
  certified_prime (a:=2) (f:=[(2, 2), (4211, 1), (63863, 1)]) (.cons p2 (.cons p4211 (.cons p63863 .nil))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p332009 : Nat.Prime 332009 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (883, 1)]) (.cons p2 (.cons p47 (.cons p883 .nil))) (by decide +kernel)
private theorem p17928487 : Nat.Prime 17928487 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (332009, 1)]) (.cons p2 (.cons p3 (.cons p332009 .nil))) (by decide +kernel)
private theorem p107570923 : Nat.Prime 107570923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17928487, 1)]) (.cons p2 (.cons p3 (.cons p17928487 .nil))) (by decide +kernel)
private theorem p1075709231 : Nat.Prime 1075709231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (107570923, 1)]) (.cons p2 (.cons p5 (.cons p107570923 .nil))) (by decide +kernel)
private theorem row8198 : Covered 8198 8199 :=
  one (certified_pair (j:=8198) (d:=429) p1075708373 p1075709231 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p1075971037 : Nat.Prime 1075971037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (151, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p151 (.cons p2069 .nil)))))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p59243 : Nat.Prime 59243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1559, 1)]) (.cons p2 (.cons p19 (.cons p1559 .nil))) (by decide +kernel)
private theorem p1075971367 : Nat.Prime 1075971367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1009, 1), (59243, 1)]) (.cons p2 (.cons p3 (.cons p1009 (.cons p59243 .nil)))) (by decide +kernel)
private theorem row8199 : Covered 8199 8200 :=
  one (certified_pair (j:=8199) (d:=165) p1075971037 p1075971367 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1076233601 : Nat.Prime 1076233601 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 2), (13, 1), (41, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p631 .nil))))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p66467 : Nat.Prime 66467 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (199, 1)]) (.cons p2 (.cons p167 (.cons p199 .nil))) (by decide +kernel)
private theorem p538116833 : Nat.Prime 538116833 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (23, 1), (66467, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p66467 .nil)))) (by decide +kernel)
private theorem p1076233667 : Nat.Prime 1076233667 :=
  certified_prime (a:=2) (f:=[(2, 1), (538116833, 1)]) (.cons p2 (.cons p538116833 .nil)) (by decide +kernel)
private theorem row8200 : Covered 8200 8201 :=
  one (certified_pair (j:=8200) (d:=33) p1076233601 p1076233667 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p31091 : Nat.Prime 31091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3109, 1)]) (.cons p2 (.cons p5 (.cons p3109 .nil))) (by decide +kernel)
private theorem p994913 : Nat.Prime 994913 :=
  certified_prime (a:=3) (f:=[(2, 5), (31091, 1)]) (.cons p2 (.cons p31091 .nil)) (by decide +kernel)
private theorem p1076495867 : Nat.Prime 1076495867 :=
  certified_prime (a:=2) (f:=[(2, 1), (541, 1), (994913, 1)]) (.cons p2 (.cons p541 (.cons p994913 .nil))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p105871 : Nat.Prime 105871 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3529 .nil)))) (by decide +kernel)
private theorem p1076496329 : Nat.Prime 1076496329 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1), (105871, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p105871 .nil)))) (by decide +kernel)
private theorem row8201 : Covered 8201 8202 :=
  one (certified_pair (j:=8201) (d:=231) p1076495867 p1076496329 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1076758159 : Nat.Prime 1076758159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (797, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p797 (.cons p1693 .nil)))))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p8647 : Nat.Prime 8647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1076759029 : Nat.Prime 1076759029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (1153, 1), (8647, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p8647 .nil)))) (by decide +kernel)
private theorem row8202 : Covered 8202 8203 :=
  one (certified_pair (j:=8202) (d:=435) p1076758159 p1076759029 (by decide +kernel))
private theorem p298013 : Nat.Prime 298013 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (521, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p521 .nil)))) (by decide +kernel)
private theorem p1077018983 : Nat.Prime 1077018983 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (139, 1), (298013, 1)]) (.cons p2 (.cons p13 (.cons p139 (.cons p298013 .nil)))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1313443 : Nat.Prime 1313443 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p1077023261 : Nat.Prime 1077023261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (41, 1), (1313443, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1313443 .nil)))) (by decide +kernel)
private theorem row8203 : Covered 8203 8204 :=
  one (certified_pair (j:=8203) (d:=2139) p1077018983 p1077023261 (by decide +kernel))
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p89669 : Nat.Prime 89669 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (773, 1)]) (.cons p2 (.cons p29 (.cons p773 .nil))) (by decide +kernel)
private theorem p1077283367 : Nat.Prime 1077283367 :=
  certified_prime (a:=5) (f:=[(2, 1), (6007, 1), (89669, 1)]) (.cons p2 (.cons p6007 (.cons p89669 .nil))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p17791 : Nat.Prime 17791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p320239 : Nat.Prime 320239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17791, 1)]) (.cons p2 (.cons p3 (.cons p17791 .nil))) (by decide +kernel)
private theorem p1077283997 : Nat.Prime 1077283997 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 2), (320239, 1)]) (.cons p2 (.cons p29 (.cons p320239 .nil))) (by decide +kernel)
private theorem row8204 : Covered 8204 8205 :=
  one (certified_pair (j:=8204) (d:=315) p1077283367 p1077283997 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p338851 : Nat.Prime 338851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 .nil)))) (by decide +kernel)
private theorem p1077546181 : Nat.Prime 1077546181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (338851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p338851 .nil))))) (by decide +kernel)
private theorem p15401 : Nat.Prime 15401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1077546367 : Nat.Prime 1077546367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 2), (23, 1), (15401, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p15401 .nil))))) (by decide +kernel)
private theorem row8205 : Covered 8205 8206 :=
  one (certified_pair (j:=8205) (d:=93) p1077546181 p1077546367 (by decide +kernel))
private theorem p229321 : Nat.Prime 229321 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p538904351 : Nat.Prime 538904351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1), (229321, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p229321 .nil)))) (by decide +kernel)
private theorem p1077808703 : Nat.Prime 1077808703 :=
  certified_prime (a:=5) (f:=[(2, 1), (538904351, 1)]) (.cons p2 (.cons p538904351 .nil)) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p342379 : Nat.Prime 342379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p827 .nil)))) (by decide +kernel)
private theorem p1077809093 : Nat.Prime 1077809093 :=
  certified_prime (a:=2) (f:=[(2, 2), (787, 1), (342379, 1)]) (.cons p2 (.cons p787 (.cons p342379 .nil))) (by decide +kernel)
private theorem row8206 : Covered 8206 8207 :=
  one (certified_pair (j:=8206) (d:=195) p1077808703 p1077809093 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p1078071521 : Nat.Prime 1078071521 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (29, 1), (283, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p283 (.cons p821 .nil))))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3433349 : Nat.Prime 3433349 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (67, 1), (557, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p557 .nil)))) (by decide +kernel)
private theorem p1078071587 : Nat.Prime 1078071587 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (3433349, 1)]) (.cons p2 (.cons p157 (.cons p3433349 .nil))) (by decide +kernel)
private theorem row8207 : Covered 8207 8208 :=
  one (certified_pair (j:=8207) (d:=33) p1078071521 p1078071587 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1283731 : Nat.Prime 1283731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (6113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6113 .nil))))) (by decide +kernel)
private theorem p1078334041 : Nat.Prime 1078334041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1283731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1283731 .nil))))) (by decide +kernel)
private theorem p41117 : Nat.Prime 41117 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (541, 1)]) (.cons p2 (.cons p19 (.cons p541 .nil))) (by decide +kernel)
private theorem p1078334443 : Nat.Prime 1078334443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (47, 1), (41117, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p41117 .nil))))) (by decide +kernel)
private theorem row8208 : Covered 8208 8209 :=
  one (certified_pair (j:=8208) (d:=201) p1078334041 p1078334443 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6344687 : Nat.Prime 6344687 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1), (1033, 1)]) (.cons p2 (.cons p37 (.cons p83 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p1078596791 : Nat.Prime 1078596791 :=
  certified_prime (a:=43) (f:=[(2, 1), (5, 1), (17, 1), (6344687, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p6344687 .nil)))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p27611 : Nat.Prime 27611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p1049219 : Nat.Prime 1049219 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (27611, 1)]) (.cons p2 (.cons p19 (.cons p27611 .nil))) (by decide +kernel)
private theorem p1078597133 : Nat.Prime 1078597133 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (1049219, 1)]) (.cons p2 (.cons p257 (.cons p1049219 .nil))) (by decide +kernel)
private theorem row8209 : Covered 8209 8210 :=
  one (certified_pair (j:=8209) (d:=171) p1078596791 p1078597133 (by decide +kernel))
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p1078859351 : Nat.Prime 1078859351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (3821, 1), (5647, 1)]) (.cons p2 (.cons p5 (.cons p3821 (.cons p5647 .nil)))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p1078860077 : Nat.Prime 1078860077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (59, 1), (331, 1), (1973, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p331 (.cons p1973 .nil))))) (by decide +kernel)
private theorem row8210 : Covered 8210 8211 :=
  one (certified_pair (j:=8210) (d:=363) p1078859351 p1078860077 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p673609 : Nat.Prime 673609 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1079121619 : Nat.Prime 1079121619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (89, 1), (673609, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p673609 .nil)))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p307969 : Nat.Prime 307969 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p1079123377 : Nat.Prime 1079123377 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (73, 1), (307969, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p307969 .nil)))) (by decide +kernel)
private theorem row8211 : Covered 8211 8212 :=
  one (certified_pair (j:=8211) (d:=879) p1079121619 p1079123377 (by decide +kernel))
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p3854947 : Nat.Prime 3854947 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (89, 1), (7219, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p7219 .nil)))) (by decide +kernel)
private theorem p1079385161 : Nat.Prime 1079385161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (3854947, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3854947 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8704721 : Nat.Prime 8704721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1), (2053, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p2053 .nil)))) (by decide +kernel)
private theorem p17409443 : Nat.Prime 17409443 :=
  certified_prime (a:=2) (f:=[(2, 1), (8704721, 1)]) (.cons p2 (.cons p8704721 .nil)) (by decide +kernel)
private theorem p1079385467 : Nat.Prime 1079385467 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (17409443, 1)]) (.cons p2 (.cons p31 (.cons p17409443 .nil))) (by decide +kernel)
private theorem row8212 : Covered 8212 8213 :=
  one (certified_pair (j:=8212) (d:=153) p1079385161 p1079385467 (by decide +kernel))
private theorem p38449 : Nat.Prime 38449 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p20762461 : Nat.Prime 20762461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (38449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38449 .nil)))) (by decide +kernel)
private theorem p1079647973 : Nat.Prime 1079647973 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (20762461, 1)]) (.cons p2 (.cons p13 (.cons p20762461 .nil))) (by decide +kernel)
private theorem p23369 : Nat.Prime 23369 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p1962997 : Nat.Prime 1962997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23369 .nil)))) (by decide +kernel)
private theorem p1079648351 : Nat.Prime 1079648351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (1962997, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1962997 .nil)))) (by decide +kernel)
private theorem row8213 : Covered 8213 8214 :=
  one (certified_pair (j:=8213) (d:=189) p1079647973 p1079648351 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1079910631 : Nat.Prime 1079910631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (59, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p383 .nil))))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p1079911453 : Nat.Prime 1079911453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (449, 1), (5417, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p449 (.cons p5417 .nil))))) (by decide +kernel)
private theorem row8214 : Covered 8214 8215 :=
  one (certified_pair (j:=8214) (d:=411) p1079910631 p1079911453 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p21283 : Nat.Prime 21283 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p3547 .nil))) (by decide +kernel)
private theorem p85133 : Nat.Prime 85133 :=
  certified_prime (a:=2) (f:=[(2, 2), (21283, 1)]) (.cons p2 (.cons p21283 .nil)) (by decide +kernel)
private theorem p170267 : Nat.Prime 170267 :=
  certified_prime (a:=2) (f:=[(2, 1), (85133, 1)]) (.cons p2 (.cons p85133 .nil)) (by decide +kernel)
private theorem p1080173849 : Nat.Prime 1080173849 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (61, 1), (170267, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p170267 .nil)))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p77023 : Nat.Prime 77023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p389 .nil)))) (by decide +kernel)
private theorem p308093 : Nat.Prime 308093 :=
  certified_prime (a:=2) (f:=[(2, 2), (77023, 1)]) (.cons p2 (.cons p77023 .nil)) (by decide +kernel)
private theorem p1080174059 : Nat.Prime 1080174059 :=
  certified_prime (a:=2) (f:=[(2, 1), (1753, 1), (308093, 1)]) (.cons p2 (.cons p1753 (.cons p308093 .nil))) (by decide +kernel)
private theorem row8215 : Covered 8215 8216 :=
  one (certified_pair (j:=8215) (d:=105) p1080173849 p1080174059 (by decide +kernel))
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p13217 : Nat.Prime 13217 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p1080436883 : Nat.Prime 1080436883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5839, 1), (13217, 1)]) (.cons p2 (.cons p7 (.cons p5839 (.cons p13217 .nil)))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p67527307 : Nat.Prime 67527307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (83, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p83 (.cons p587 .nil)))))) (by decide +kernel)
private theorem p1080436913 : Nat.Prime 1080436913 :=
  certified_prime (a:=3) (f:=[(2, 4), (67527307, 1)]) (.cons p2 (.cons p67527307 .nil)) (by decide +kernel)
private theorem row8216 : Covered 8216 8217 :=
  one (certified_pair (j:=8216) (d:=15) p1080436883 p1080436913 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p22811 : Nat.Prime 22811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (2281, 1)]) (.cons p2 (.cons p5 (.cons p2281 .nil))) (by decide +kernel)
private theorem p182489 : Nat.Prime 182489 :=
  certified_prime (a:=3) (f:=[(2, 3), (22811, 1)]) (.cons p2 (.cons p22811 .nil)) (by decide +kernel)
private theorem p1080699859 : Nat.Prime 1080699859 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (47, 1), (182489, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p182489 .nil))))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p24499 : Nat.Prime 24499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p1080699889 : Nat.Prime 1080699889 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (919, 1), (24499, 1)]) (.cons p2 (.cons p3 (.cons p919 (.cons p24499 .nil)))) (by decide +kernel)
private theorem row8217 : Covered 8217 8218 :=
  one (certified_pair (j:=8217) (d:=15) p1080699859 p1080699889 (by decide +kernel))
private theorem p84017 : Nat.Prime 84017 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (89, 1)]) (.cons p2 (.cons p59 (.cons p89 .nil))) (by decide +kernel)
private theorem p1080962723 : Nat.Prime 1080962723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (919, 1), (84017, 1)]) (.cons p2 (.cons p7 (.cons p919 (.cons p84017 .nil)))) (by decide +kernel)
private theorem p53197 : Nat.Prime 53197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p1080963041 : Nat.Prime 1080963041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (127, 1), (53197, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p53197 .nil)))) (by decide +kernel)
private theorem row8218 : Covered 8218 8219 :=
  one (certified_pair (j:=8218) (d:=159) p1080962723 p1080963041 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1081225757 : Nat.Prime 1081225757 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (89, 1), (307, 1), (761, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p307 (.cons p761 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p20627 : Nat.Prime 20627 :=
  certified_prime (a:=2) (f:=[(2, 1), (10313, 1)]) (.cons p2 (.cons p10313 .nil)) (by decide +kernel)
private theorem p26209 : Nat.Prime 26209 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1081226087 : Nat.Prime 1081226087 :=
  certified_prime (a:=5) (f:=[(2, 1), (20627, 1), (26209, 1)]) (.cons p2 (.cons p20627 (.cons p26209 .nil))) (by decide +kernel)
private theorem row8219 : Covered 8219 8220 :=
  one (certified_pair (j:=8219) (d:=165) p1081225757 p1081226087 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p156059 : Nat.Prime 156059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1081488871 : Nat.Prime 1081488871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (156059, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p156059 .nil)))))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1081489117 : Nat.Prime 1081489117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (1223, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1223 (.cons p1249 .nil))))) (by decide +kernel)
private theorem row8220 : Covered 8220 8221 :=
  one (certified_pair (j:=8220) (d:=123) p1081488871 p1081489117 (by decide +kernel))
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p6637 : Nat.Prime 6637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1081751357 : Nat.Prime 1081751357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (5821, 1), (6637, 1)]) (.cons p2 (.cons p7 (.cons p5821 (.cons p6637 .nil)))) (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p46511 : Nat.Prime 46511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (4651, 1)]) (.cons p2 (.cons p5 (.cons p4651 .nil))) (by decide +kernel)
private theorem p1081752839 : Nat.Prime 1081752839 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (401, 1), (46511, 1)]) (.cons p2 (.cons p29 (.cons p401 (.cons p46511 .nil)))) (by decide +kernel)
private theorem row8221 : Covered 8221 8222 :=
  one (certified_pair (j:=8221) (d:=741) p1081751357 p1081752839 (by decide +kernel))
private theorem p8269 : Nat.Prime 8269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p32713 : Nat.Prime 32713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1082015189 : Nat.Prime 1082015189 :=
  certified_prime (a:=2) (f:=[(2, 2), (8269, 1), (32713, 1)]) (.cons p2 (.cons p8269 (.cons p32713 .nil))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p213247 : Nat.Prime 213247 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (11, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p359 .nil)))) (by decide +kernel)
private theorem p1082015279 : Nat.Prime 1082015279 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (59, 1), (213247, 1)]) (.cons p2 (.cons p43 (.cons p59 (.cons p213247 .nil)))) (by decide +kernel)
private theorem row8222 : Covered 8222 8223 :=
  one (certified_pair (j:=8222) (d:=45) p1082015189 p1082015279 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p1082278381 : Nat.Prime 1082278381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (193, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p193 (.cons p4919 .nil)))))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p6680731 : Nat.Prime 6680731 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p1097 .nil)))))) (by decide +kernel)
private theorem p1082278423 : Nat.Prime 1082278423 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (6680731, 1)]) (.cons p2 (.cons p3 (.cons p6680731 .nil))) (by decide +kernel)
private theorem row8223 : Covered 8223 8224 :=
  one (certified_pair (j:=8223) (d:=21) p1082278381 p1082278423 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p1082541461 : Nat.Prime 1082541461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (13, 1), (23, 1), (2351, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p23 (.cons p2351 .nil))))))) (by decide +kernel)
private theorem p309121 : Nat.Prime 309121 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1082541743 : Nat.Prime 1082541743 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (103, 1), (309121, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p309121 .nil)))) (by decide +kernel)
private theorem row8224 : Covered 8224 8225 :=
  one (certified_pair (j:=8224) (d:=141) p1082541461 p1082541743 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p16183 : Nat.Prime 16183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1082804531 : Nat.Prime 1082804531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6691, 1), (16183, 1)]) (.cons p2 (.cons p5 (.cons p6691 (.cons p16183 .nil)))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1082805137 : Nat.Prime 1082805137 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1), (157, 1), (463, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p157 (.cons p463 .nil))))) (by decide +kernel)
private theorem row8225 : Covered 8225 8226 :=
  one (certified_pair (j:=8225) (d:=303) p1082804531 p1082805137 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p136751 : Nat.Prime 136751 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 3), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p8205061 : Nat.Prime 8205061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (136751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p136751 .nil)))) (by decide +kernel)
private theorem p1083068053 : Nat.Prime 1083068053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (8205061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8205061 .nil)))) (by decide +kernel)
private theorem p14449 : Nat.Prime 14449 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1083068143 : Nat.Prime 1083068143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (31, 2), (14449, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p14449 .nil))))) (by decide +kernel)
private theorem row8226 : Covered 8226 8227 :=
  one (certified_pair (j:=8226) (d:=45) p1083068053 p1083068143 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p30829 : Nat.Prime 30829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 .nil)))) (by decide +kernel)
private theorem p1083331061 : Nat.Prime 1083331061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (251, 1), (30829, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p251 (.cons p30829 .nil))))) (by decide +kernel)
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p56713 : Nat.Prime 56713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1083331727 : Nat.Prime 1083331727 :=
  certified_prime (a:=5) (f:=[(2, 1), (9551, 1), (56713, 1)]) (.cons p2 (.cons p9551 (.cons p56713 .nil))) (by decide +kernel)
private theorem row8227 : Covered 8227 8228 :=
  one (certified_pair (j:=8227) (d:=333) p1083331061 p1083331727 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p54727 : Nat.Prime 54727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p49254301 : Nat.Prime 49254301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (54727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p54727 .nil)))) (by decide +kernel)
private theorem p1083594623 : Nat.Prime 1083594623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (49254301, 1)]) (.cons p2 (.cons p11 (.cons p49254301 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p100519 : Nat.Prime 100519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p1083594821 : Nat.Prime 1083594821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (11, 1), (100519, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p100519 .nil))))) (by decide +kernel)
private theorem row8228 : Covered 8228 8229 :=
  one (certified_pair (j:=8228) (d:=99) p1083594623 p1083594821 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p35999 : Nat.Prime 35999 :=
  certified_prime (a:=13) (f:=[(2, 1), (41, 1), (439, 1)]) (.cons p2 (.cons p41 (.cons p439 .nil))) (by decide +kernel)
private theorem p1083857893 : Nat.Prime 1083857893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (193, 1), (35999, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p193 (.cons p35999 .nil))))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1083858271 : Nat.Prime 1083858271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (101, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p101 (.cons p1049 .nil))))))) (by decide +kernel)
private theorem row8229 : Covered 8229 8230 :=
  one (certified_pair (j:=8229) (d:=189) p1083857893 p1083858271 (by decide +kernel))
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p1084121417 : Nat.Prime 1084121417 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (17, 1), (131, 1), (8693, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p131 (.cons p8693 .nil))))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1084121531 : Nat.Prime 1084121531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (193, 1), (4423, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p193 (.cons p4423 .nil))))) (by decide +kernel)
private theorem row8230 : Covered 8230 8231 :=
  one (certified_pair (j:=8230) (d:=57) p1084121417 p1084121531 (by decide +kernel))
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p77456033 : Nat.Prime 77456033 :=
  certified_prime (a:=3) (f:=[(2, 5), (227, 1), (10663, 1)]) (.cons p2 (.cons p227 (.cons p10663 .nil))) (by decide +kernel)
private theorem p1084384463 : Nat.Prime 1084384463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (77456033, 1)]) (.cons p2 (.cons p7 (.cons p77456033 .nil))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1084385333 : Nat.Prime 1084385333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (1741, 1), (5023, 1)]) (.cons p2 (.cons p31 (.cons p1741 (.cons p5023 .nil)))) (by decide +kernel)
private theorem row8231 : Covered 8231 8232 :=
  one (certified_pair (j:=8231) (d:=435) p1084384463 p1084385333 (by decide +kernel))
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1084648261 : Nat.Prime 1084648261 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (67, 1), (11731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p67 (.cons p11731 .nil)))))) (by decide +kernel)
private theorem p8608321 : Nat.Prime 8608321 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 2), (5, 1), (7, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1084648447 : Nat.Prime 1084648447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (8608321, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8608321 .nil)))) (by decide +kernel)
private theorem row8232 : Covered 8232 8233 :=
  one (certified_pair (j:=8232) (d:=93) p1084648261 p1084648447 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6779 : Nat.Prime 6779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3389, 1)]) (.cons p2 (.cons p3389 .nil)) (by decide +kernel)
private theorem p1084911161 : Nat.Prime 1084911161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4001, 1), (6779, 1)]) (.cons p2 (.cons p5 (.cons p4001 (.cons p6779 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p542456261 : Nat.Prime 542456261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (37, 1), (661, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p661 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p1084912523 : Nat.Prime 1084912523 :=
  certified_prime (a:=2) (f:=[(2, 1), (542456261, 1)]) (.cons p2 (.cons p542456261 .nil)) (by decide +kernel)
private theorem row8233 : Covered 8233 8234 :=
  one (certified_pair (j:=8233) (d:=681) p1084911161 p1084912523 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p38183 : Nat.Prime 38183 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1123, 1)]) (.cons p2 (.cons p17 (.cons p1123 .nil))) (by decide +kernel)
private theorem p76367 : Nat.Prime 76367 :=
  certified_prime (a:=5) (f:=[(2, 1), (38183, 1)]) (.cons p2 (.cons p38183 .nil)) (by decide +kernel)
private theorem p1085175071 : Nat.Prime 1085175071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (29, 1), (76367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p76367 .nil))))) (by decide +kernel)
private theorem p10141 : Nat.Prime 10141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p162257 : Nat.Prime 162257 :=
  certified_prime (a:=3) (f:=[(2, 4), (10141, 1)]) (.cons p2 (.cons p10141 .nil)) (by decide +kernel)
private theorem p1298057 : Nat.Prime 1298057 :=
  certified_prime (a:=3) (f:=[(2, 3), (162257, 1)]) (.cons p2 (.cons p162257 .nil)) (by decide +kernel)
private theorem p1085175653 : Nat.Prime 1085175653 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (1298057, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1298057 .nil)))) (by decide +kernel)
private theorem row8234 : Covered 8234 8235 :=
  one (certified_pair (j:=8234) (d:=291) p1085175071 p1085175653 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p36181297 : Nat.Prime 36181297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (61, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p1085438911 : Nat.Prime 1085438911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (36181297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36181297 .nil)))) (by decide +kernel)
private theorem p1085438917 : Nat.Prime 1085438917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (17, 4), (19, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem row8235 : Covered 8235 8236 :=
  one (certified_pair (j:=8235) (d:=3) p1085438911 p1085438917 (by decide +kernel))
private theorem p3667913 : Nat.Prime 3667913 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1), (409, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p409 .nil)))) (by decide +kernel)
private theorem p1085702249 : Nat.Prime 1085702249 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (3667913, 1)]) (.cons p2 (.cons p37 (.cons p3667913 .nil))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p46271 : Nat.Prime 46271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p661 .nil)))) (by decide +kernel)
private theorem p542851373 : Nat.Prime 542851373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (419, 1), (46271, 1)]) (.cons p2 (.cons p7 (.cons p419 (.cons p46271 .nil)))) (by decide +kernel)
private theorem p1085702747 : Nat.Prime 1085702747 :=
  certified_prime (a:=2) (f:=[(2, 1), (542851373, 1)]) (.cons p2 (.cons p542851373 .nil)) (by decide +kernel)
private theorem row8236 : Covered 8236 8237 :=
  one (certified_pair (j:=8236) (d:=249) p1085702249 p1085702747 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1085965889 : Nat.Prime 1085965889 :=
  certified_prime (a:=6) (f:=[(2, 6), (7, 1), (733, 1), (3307, 1)]) (.cons p2 (.cons p7 (.cons p733 (.cons p3307 .nil)))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p542983169 : Nat.Prime 542983169 :=
  certified_prime (a:=3) (f:=[(2, 10), (7, 1), (13, 1), (5827, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p5827 .nil)))) (by decide +kernel)
private theorem p1085966339 : Nat.Prime 1085966339 :=
  certified_prime (a:=2) (f:=[(2, 1), (542983169, 1)]) (.cons p2 (.cons p542983169 .nil)) (by decide +kernel)
private theorem row8237 : Covered 8237 8238 :=
  one (certified_pair (j:=8237) (d:=225) p1085965889 p1085966339 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p1086229681 : Nat.Prime 1086229681 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (563, 1), (8039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p563 (.cons p8039 .nil))))) (by decide +kernel)
private theorem p12923 : Nat.Prime 12923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p1086229843 : Nat.Prime 1086229843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (12923, 1), (14009, 1)]) (.cons p2 (.cons p3 (.cons p12923 (.cons p14009 .nil)))) (by decide +kernel)
private theorem row8238 : Covered 8238 8239 :=
  one (certified_pair (j:=8238) (d:=81) p1086229681 p1086229843 (by decide +kernel))
private theorem p19841 : Nat.Prime 19841 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p54324659 : Nat.Prime 54324659 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 2), (19841, 1)]) (.cons p2 (.cons p37 (.cons p19841 .nil))) (by decide +kernel)
private theorem p1086493181 : Nat.Prime 1086493181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (54324659, 1)]) (.cons p2 (.cons p5 (.cons p54324659 .nil))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p1086493703 : Nat.Prime 1086493703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (97, 1), (379, 1), (2111, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p379 (.cons p2111 .nil))))) (by decide +kernel)
private theorem row8239 : Covered 8239 8240 :=
  one (certified_pair (j:=8239) (d:=261) p1086493181 p1086493703 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1086756707 : Nat.Prime 1086756707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (593, 1), (1657, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p593 (.cons p1657 .nil))))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1086757601 : Nat.Prime 1086757601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (29, 1), (139, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p139 (.cons p337 .nil))))) (by decide +kernel)
private theorem row8240 : Covered 8240 8241 :=
  one (certified_pair (j:=8240) (d:=447) p1086756707 p1086757601 (by decide +kernel))
private theorem p3178423 : Nat.Prime 3178423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (17, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1087020667 : Nat.Prime 1087020667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (3178423, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3178423 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p1087021129 : Nat.Prime 1087021129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (113, 1), (277, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p277 (.cons p1447 .nil))))) (by decide +kernel)
private theorem row8241 : Covered 8241 8242 :=
  one (certified_pair (j:=8241) (d:=231) p1087020667 p1087021129 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p3142441 : Nat.Prime 3142441 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p1087284587 : Nat.Prime 1087284587 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (3142441, 1)]) (.cons p2 (.cons p173 (.cons p3142441 .nil))) (by decide +kernel)
private theorem p52883 : Nat.Prime 52883 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (193, 1)]) (.cons p2 (.cons p137 (.cons p193 .nil))) (by decide +kernel)
private theorem p105767 : Nat.Prime 105767 :=
  certified_prime (a:=5) (f:=[(2, 1), (52883, 1)]) (.cons p2 (.cons p52883 .nil)) (by decide +kernel)
private theorem p1087284761 : Nat.Prime 1087284761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (257, 1), (105767, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p105767 .nil)))) (by decide +kernel)
private theorem row8242 : Covered 8242 8243 :=
  one (certified_pair (j:=8242) (d:=87) p1087284587 p1087284761 (by decide +kernel))
private theorem p29009 : Nat.Prime 29009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p1087547411 : Nat.Prime 1087547411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (163, 1), (29009, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p163 (.cons p29009 .nil))))) (by decide +kernel)
private theorem p26729 : Nat.Prime 26729 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (257, 1)]) (.cons p2 (.cons p13 (.cons p257 .nil))) (by decide +kernel)
private theorem p1087549553 : Nat.Prime 1087549553 :=
  certified_prime (a:=3) (f:=[(2, 4), (2543, 1), (26729, 1)]) (.cons p2 (.cons p2543 (.cons p26729 .nil))) (by decide +kernel)
private theorem row8243 : Covered 8243 8244 :=
  one (certified_pair (j:=8243) (d:=1071) p1087547411 p1087549553 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p57139 : Nat.Prime 57139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1087812283 : Nat.Prime 1087812283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (167, 1), (57139, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p167 (.cons p57139 .nil))))) (by decide +kernel)
private theorem p3021701 : Nat.Prime 3021701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p67 .nil))))) (by decide +kernel)
private theorem p1087812361 : Nat.Prime 1087812361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (3021701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3021701 .nil)))) (by decide +kernel)
private theorem row8244 : Covered 8244 8245 :=
  one (certified_pair (j:=8244) (d:=39) p1087812283 p1087812361 (by decide +kernel))
private theorem p23623 : Nat.Prime 23623 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1088075381 : Nat.Prime 1088075381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (47, 1), (23623, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p23623 .nil))))) (by decide +kernel)
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p38859893 : Nat.Prime 38859893 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1), (6421, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p6421 .nil)))) (by decide +kernel)
private theorem p544038503 : Nat.Prime 544038503 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (38859893, 1)]) (.cons p2 (.cons p7 (.cons p38859893 .nil))) (by decide +kernel)
private theorem p1088077007 : Nat.Prime 1088077007 :=
  certified_prime (a:=5) (f:=[(2, 1), (544038503, 1)]) (.cons p2 (.cons p544038503 .nil)) (by decide +kernel)
private theorem row8245 : Covered 8245 8246 :=
  one (certified_pair (j:=8245) (d:=813) p1088075381 p1088077007 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1088339963 : Nat.Prime 1088339963 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (1451, 1), (2953, 1)]) (.cons p2 (.cons p127 (.cons p1451 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p112339 : Nat.Prime 112339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (79, 2)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p1088340233 : Nat.Prime 1088340233 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1), (112339, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p112339 .nil)))) (by decide +kernel)
private theorem row8246 : Covered 8246 8247 :=
  one (certified_pair (j:=8246) (d:=135) p1088339963 p1088340233 (by decide +kernel))
private theorem p81727 : Nat.Prime 81727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p257 .nil)))) (by decide +kernel)
private theorem p1088603641 : Nat.Prime 1088603641 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (37, 1), (81727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p81727 .nil))))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p1088604427 : Nat.Prime 1088604427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (43, 1), (199, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 (.cons p199 (.cons p233 .nil))))))) (by decide +kernel)
private theorem row8247 : Covered 8247 8248 :=
  one (certified_pair (j:=8247) (d:=393) p1088603641 p1088604427 (by decide +kernel))
private theorem p29021 : Nat.Prime 29021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p1451 .nil))) (by decide +kernel)
private theorem p1088867921 : Nat.Prime 1088867921 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (67, 1), (29021, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p29021 .nil))))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p11583703 : Nat.Prime 11583703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (29, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p569 .nil))))) (by decide +kernel)
private theorem p1088868083 : Nat.Prime 1088868083 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (11583703, 1)]) (.cons p2 (.cons p47 (.cons p11583703 .nil))) (by decide +kernel)
private theorem row8248 : Covered 8248 8249 :=
  one (certified_pair (j:=8248) (d:=81) p1088867921 p1088868083 (by decide +kernel))
private theorem p106319 : Nat.Prime 106319 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (53, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1089131837 : Nat.Prime 1089131837 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (197, 1), (106319, 1)]) (.cons p2 (.cons p13 (.cons p197 (.cons p106319 .nil)))) (by decide +kernel)
private theorem p244529 : Nat.Prime 244529 :=
  certified_prime (a:=6) (f:=[(2, 4), (17, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1089132167 : Nat.Prime 1089132167 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (131, 1), (244529, 1)]) (.cons p2 (.cons p17 (.cons p131 (.cons p244529 .nil)))) (by decide +kernel)
private theorem row8249 : Covered 8249 8250 :=
  one (certified_pair (j:=8249) (d:=165) p1089131837 p1089132167 (by decide +kernel))
private theorem p156253 : Nat.Prime 156253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p449 .nil)))) (by decide +kernel)
private theorem p1089395917 : Nat.Prime 1089395917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (83, 1), (156253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p156253 .nil))))) (by decide +kernel)
private theorem p13729 : Nat.Prime 13729 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1089396151 : Nat.Prime 1089396151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (23, 2), (13729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p13729 .nil))))) (by decide +kernel)
private theorem row8250 : Covered 8250 8251 :=
  one (certified_pair (j:=8250) (d:=117) p1089395917 p1089396151 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p80489 : Nat.Prime 80489 :=
  certified_prime (a:=3) (f:=[(2, 3), (10061, 1)]) (.cons p2 (.cons p10061 .nil)) (by decide +kernel)
private theorem p1089660083 : Nat.Prime 1089660083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (967, 1), (80489, 1)]) (.cons p2 (.cons p7 (.cons p967 (.cons p80489 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p28579 : Nat.Prime 28579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p433 .nil)))) (by decide +kernel)
private theorem p1089660113 : Nat.Prime 1089660113 :=
  certified_prime (a:=3) (f:=[(2, 4), (2383, 1), (28579, 1)]) (.cons p2 (.cons p2383 (.cons p28579 .nil))) (by decide +kernel)
private theorem row8251 : Covered 8251 8252 :=
  one (certified_pair (j:=8251) (d:=15) p1089660083 p1089660113 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p16519 : Nat.Prime 16519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p1089923621 : Nat.Prime 1089923621 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (3299, 1), (16519, 1)]) (.cons p2 (.cons p5 (.cons p3299 (.cons p16519 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p65587 : Nat.Prime 65587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p643 .nil)))) (by decide +kernel)
private theorem p1089924767 : Nat.Prime 1089924767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1187, 1), (65587, 1)]) (.cons p2 (.cons p7 (.cons p1187 (.cons p65587 .nil)))) (by decide +kernel)
private theorem row8252 : Covered 8252 8253 :=
  one (certified_pair (j:=8252) (d:=573) p1089923621 p1089924767 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p24481 : Nat.Prime 24481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1090187893 : Nat.Prime 1090187893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1237, 1), (24481, 1)]) (.cons p2 (.cons p3 (.cons p1237 (.cons p24481 .nil)))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1090188751 : Nat.Prime 1090188751 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 4), (7, 2), (17, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p349 .nil)))))) (by decide +kernel)
private theorem row8253 : Covered 8253 8254 :=
  one (certified_pair (j:=8253) (d:=429) p1090187893 p1090188751 (by decide +kernel))
private theorem p1090452317 : Nat.Prime 1090452317 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (53, 1), (193, 1), (919, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p193 (.cons p919 .nil))))) (by decide +kernel)
private theorem p12689 : Nat.Prime 12689 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p61 .nil))) (by decide +kernel)
private theorem p101513 : Nat.Prime 101513 :=
  certified_prime (a:=3) (f:=[(2, 3), (12689, 1)]) (.cons p2 (.cons p12689 .nil)) (by decide +kernel)
private theorem p1090452647 : Nat.Prime 1090452647 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (131, 1), (101513, 1)]) (.cons p2 (.cons p41 (.cons p131 (.cons p101513 .nil)))) (by decide +kernel)
private theorem row8254 : Covered 8254 8255 :=
  one (certified_pair (j:=8254) (d:=165) p1090452317 p1090452647 (by decide +kernel))
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p78809 : Nat.Prime 78809 :=
  certified_prime (a:=3) (f:=[(2, 3), (9851, 1)]) (.cons p2 (.cons p9851 .nil)) (by decide +kernel)
private theorem p136339571 : Nat.Prime 136339571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (173, 1), (78809, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p78809 .nil)))) (by decide +kernel)
private theorem p1090716569 : Nat.Prime 1090716569 :=
  certified_prime (a:=3) (f:=[(2, 3), (136339571, 1)]) (.cons p2 (.cons p136339571 .nil)) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p1090716779 : Nat.Prime 1090716779 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (1217, 1), (5399, 1)]) (.cons p2 (.cons p83 (.cons p1217 (.cons p5399 .nil)))) (by decide +kernel)
private theorem row8255 : Covered 8255 8256 :=
  one (certified_pair (j:=8255) (d:=105) p1090716569 p1090716779 (by decide +kernel))
private theorem p366593 : Nat.Prime 366593 :=
  certified_prime (a:=3) (f:=[(2, 11), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p1090980769 : Nat.Prime 1090980769 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (31, 1), (366593, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p366593 .nil)))) (by decide +kernel)
private theorem p13691 : Nat.Prime 13691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 2)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p1090981027 : Nat.Prime 1090981027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (233, 1), (13691, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p233 (.cons p13691 .nil))))) (by decide +kernel)
private theorem row8256 : Covered 8256 8257 :=
  one (certified_pair (j:=8256) (d:=129) p1090980769 p1090981027 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p1806697 : Nat.Prime 1806697 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (23, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p1091244989 : Nat.Prime 1091244989 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (1806697, 1)]) (.cons p2 (.cons p151 (.cons p1806697 .nil))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p16987 : Nat.Prime 16987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p3737141 : Nat.Prime 3737141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (16987, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p16987 .nil)))) (by decide +kernel)
private theorem p7474283 : Nat.Prime 7474283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3737141, 1)]) (.cons p2 (.cons p3737141 .nil)) (by decide +kernel)
private theorem p1091245319 : Nat.Prime 1091245319 :=
  certified_prime (a:=13) (f:=[(2, 1), (73, 1), (7474283, 1)]) (.cons p2 (.cons p73 (.cons p7474283 .nil))) (by decide +kernel)
private theorem row8257 : Covered 8257 8258 :=
  one (certified_pair (j:=8257) (d:=165) p1091244989 p1091245319 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p41603 : Nat.Prime 41603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p83207 : Nat.Prime 83207 :=
  certified_prime (a:=5) (f:=[(2, 1), (41603, 1)]) (.cons p2 (.cons p41603 .nil)) (by decide +kernel)
private theorem p1091509427 : Nat.Prime 1091509427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (937, 1), (83207, 1)]) (.cons p2 (.cons p7 (.cons p937 (.cons p83207 .nil)))) (by decide +kernel)
private theorem p68219341 : Nat.Prime 68219341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (59, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p2753 .nil)))))) (by decide +kernel)
private theorem p1091509457 : Nat.Prime 1091509457 :=
  certified_prime (a:=3) (f:=[(2, 4), (68219341, 1)]) (.cons p2 (.cons p68219341 .nil)) (by decide +kernel)
private theorem row8258 : Covered 8258 8259 :=
  one (certified_pair (j:=8258) (d:=15) p1091509427 p1091509457 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p1091773681 : Nat.Prime 1091773681 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (79, 1), (89, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p89 (.cons p647 .nil)))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p1091773843 : Nat.Prime 1091773843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1), (613, 1), (2939, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p613 (.cons p2939 .nil))))) (by decide +kernel)
private theorem row8259 : Covered 8259 8260 :=
  one (certified_pair (j:=8259) (d:=81) p1091773681 p1091773843 (by decide +kernel))
private theorem p239587 : Nat.Prime 239587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p547 .nil)))) (by decide +kernel)
private theorem p1092037547 : Nat.Prime 1092037547 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (53, 1), (239587, 1)]) (.cons p2 (.cons p43 (.cons p53 (.cons p239587 .nil)))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p1092038681 : Nat.Prime 1092038681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (191, 1), (7523, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p191 (.cons p7523 .nil))))) (by decide +kernel)
private theorem row8260 : Covered 8260 8261 :=
  one (certified_pair (j:=8260) (d:=567) p1092037547 p1092038681 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p11243 : Nat.Prime 11243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1092302423 : Nat.Prime 1092302423 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (1567, 1), (11243, 1)]) (.cons p2 (.cons p31 (.cons p1567 (.cons p11243 .nil)))) (by decide +kernel)
private theorem p23557 : Nat.Prime 23557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p94229 : Nat.Prime 94229 :=
  certified_prime (a:=2) (f:=[(2, 2), (23557, 1)]) (.cons p2 (.cons p23557 .nil)) (by decide +kernel)
private theorem p273075643 : Nat.Prime 273075643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (94229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p94229 .nil))))) (by decide +kernel)
private theorem p1092302573 : Nat.Prime 1092302573 :=
  certified_prime (a:=2) (f:=[(2, 2), (273075643, 1)]) (.cons p2 (.cons p273075643 .nil)) (by decide +kernel)
private theorem row8261 : Covered 8261 8262 :=
  one (certified_pair (j:=8261) (d:=75) p1092302423 p1092302573 (by decide +kernel))
private theorem p76963 : Nat.Prime 76963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1092566749 : Nat.Prime 1092566749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 2), (76963, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p76963 .nil))))) (by decide +kernel)
private theorem p466909 : Nat.Prime 466909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p73 .nil))))) (by decide +kernel)
private theorem p60698171 : Nat.Prime 60698171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (466909, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p466909 .nil)))) (by decide +kernel)
private theorem p1092567079 : Nat.Prime 1092567079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (60698171, 1)]) (.cons p2 (.cons p3 (.cons p60698171 .nil))) (by decide +kernel)
private theorem row8262 : Covered 8262 8263 :=
  one (certified_pair (j:=8262) (d:=165) p1092566749 p1092567079 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1092830861 : Nat.Prime 1092830861 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (11, 3), (61, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 (.cons p673 .nil))))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p98047 : Nat.Prime 98047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p419 .nil)))) (by decide +kernel)
private theorem p1092831863 : Nat.Prime 1092831863 :=
  certified_prime (a:=5) (f:=[(2, 1), (5573, 1), (98047, 1)]) (.cons p2 (.cons p5573 (.cons p98047 .nil))) (by decide +kernel)
private theorem row8263 : Covered 8263 8264 :=
  one (certified_pair (j:=8263) (d:=501) p1092830861 p1092831863 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p28765679 : Nat.Prime 28765679 :=
  certified_prime (a:=13) (f:=[(2, 1), (1049, 1), (13711, 1)]) (.cons p2 (.cons p1049 (.cons p13711 .nil))) (by decide +kernel)
private theorem p1093095803 : Nat.Prime 1093095803 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (28765679, 1)]) (.cons p2 (.cons p19 (.cons p28765679 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p41849 : Nat.Prime 41849 :=
  certified_prime (a:=3) (f:=[(2, 3), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p1093095881 : Nat.Prime 1093095881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (653, 1), (41849, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p41849 .nil)))) (by decide +kernel)
private theorem row8264 : Covered 8264 8265 :=
  one (certified_pair (j:=8264) (d:=39) p1093095803 p1093095881 (by decide +kernel))
private theorem p72169 : Nat.Prime 72169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1093360351 : Nat.Prime 1093360351 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 2), (101, 1), (72169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p72169 .nil))))) (by decide +kernel)
private theorem p1093360357 : Nat.Prime 1093360357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (11, 2), (167, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 .nil)))) (by decide +kernel)
private theorem row8265 : Covered 8265 8266 :=
  one (certified_pair (j:=8265) (d:=3) p1093360351 p1093360357 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p54681229 : Nat.Prime 54681229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (97, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p546812291 : Nat.Prime 546812291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (54681229, 1)]) (.cons p2 (.cons p5 (.cons p54681229 .nil))) (by decide +kernel)
private theorem p1093624583 : Nat.Prime 1093624583 :=
  certified_prime (a:=5) (f:=[(2, 1), (546812291, 1)]) (.cons p2 (.cons p546812291 .nil)) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1093625213 : Nat.Prime 1093625213 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (1297, 1), (2969, 1)]) (.cons p2 (.cons p71 (.cons p1297 (.cons p2969 .nil)))) (by decide +kernel)
private theorem row8266 : Covered 8266 8267 :=
  one (certified_pair (j:=8266) (d:=315) p1093624583 p1093625213 (by decide +kernel))
private theorem p19751 : Nat.Prime 19751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p78134957 : Nat.Prime 78134957 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (43, 1), (19751, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p19751 .nil)))) (by decide +kernel)
private theorem p1093889399 : Nat.Prime 1093889399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (78134957, 1)]) (.cons p2 (.cons p7 (.cons p78134957 .nil))) (by decide +kernel)
private theorem p1608661 : Nat.Prime 1608661 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 5), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p16086611 : Nat.Prime 16086611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1608661, 1)]) (.cons p2 (.cons p5 (.cons p1608661 .nil))) (by decide +kernel)
private theorem p1093889549 : Nat.Prime 1093889549 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (16086611, 1)]) (.cons p2 (.cons p17 (.cons p16086611 .nil))) (by decide +kernel)
private theorem row8267 : Covered 8267 8268 :=
  one (certified_pair (j:=8267) (d:=75) p1093889399 p1093889549 (by decide +kernel))
private theorem p4341881 : Nat.Prime 4341881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (29, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p197 .nil))))) (by decide +kernel)
private theorem p1094154013 : Nat.Prime 1094154013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (4341881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4341881 .nil)))) (by decide +kernel)
private theorem p7294361 : Nat.Prime 7294361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 2), (631, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p631 .nil)))) (by decide +kernel)
private theorem p1094154151 : Nat.Prime 1094154151 :=
  certified_prime (a:=33) (f:=[(2, 1), (3, 1), (5, 2), (7294361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7294361 .nil)))) (by decide +kernel)
private theorem row8268 : Covered 8268 8269 :=
  one (certified_pair (j:=8268) (d:=69) p1094154013 p1094154151 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p17471 : Nat.Prime 17471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1747, 1)]) (.cons p2 (.cons p5 (.cons p1747 .nil))) (by decide +kernel)
private theorem p31321 : Nat.Prime 31321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1094418383 : Nat.Prime 1094418383 :=
  certified_prime (a:=5) (f:=[(2, 1), (17471, 1), (31321, 1)]) (.cons p2 (.cons p17471 (.cons p31321 .nil))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p7817279 : Nat.Prime 7817279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (73, 1), (7649, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p7649 .nil)))) (by decide +kernel)
private theorem p1094419061 : Nat.Prime 1094419061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (7817279, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7817279 .nil)))) (by decide +kernel)
private theorem row8269 : Covered 8269 8270 :=
  one (certified_pair (j:=8269) (d:=339) p1094418383 p1094419061 (by decide +kernel))
private theorem p9109 : Nat.Prime 9109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p78191657 : Nat.Prime 78191657 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (37, 1), (9109, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p9109 .nil)))) (by decide +kernel)
private theorem p1094683199 : Nat.Prime 1094683199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (78191657, 1)]) (.cons p2 (.cons p7 (.cons p78191657 .nil))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1094683589 : Nat.Prime 1094683589 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (1171, 1), (2269, 1)]) (.cons p2 (.cons p103 (.cons p1171 (.cons p2269 .nil)))) (by decide +kernel)
private theorem row8270 : Covered 8270 8271 :=
  one (certified_pair (j:=8270) (d:=195) p1094683199 p1094683589 (by decide +kernel))
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p1094948047 : Nat.Prime 1094948047 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (3581, 1), (16987, 1)]) (.cons p2 (.cons p3 (.cons p3581 (.cons p16987 .nil)))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1094948149 : Nat.Prime 1094948149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (199, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p199 (.cons p2113 .nil)))))) (by decide +kernel)
private theorem row8271 : Covered 8271 8272 :=
  one (certified_pair (j:=8271) (d:=51) p1094948047 p1094948149 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p202817 : Nat.Prime 202817 :=
  certified_prime (a:=3) (f:=[(2, 6), (3169, 1)]) (.cons p2 (.cons p3169 .nil)) (by decide +kernel)
private theorem p1216903 : Nat.Prime 1216903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (202817, 1)]) (.cons p2 (.cons p3 (.cons p202817 .nil))) (by decide +kernel)
private theorem p109521271 : Nat.Prime 109521271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1216903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1216903 .nil)))) (by decide +kernel)
private theorem p1095212711 : Nat.Prime 1095212711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (109521271, 1)]) (.cons p2 (.cons p5 (.cons p109521271 .nil))) (by decide +kernel)
private theorem p944149 : Nat.Prime 944149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p101 .nil))))) (by decide +kernel)
private theorem p9441491 : Nat.Prime 9441491 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (944149, 1)]) (.cons p2 (.cons p5 (.cons p944149 .nil))) (by decide +kernel)
private theorem p1095212957 : Nat.Prime 1095212957 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (9441491, 1)]) (.cons p2 (.cons p29 (.cons p9441491 .nil))) (by decide +kernel)
private theorem row8272 : Covered 8272 8273 :=
  one (certified_pair (j:=8272) (d:=123) p1095212711 p1095212957 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p547738781 : Nat.Prime 547738781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4831, 1), (5669, 1)]) (.cons p2 (.cons p5 (.cons p4831 (.cons p5669 .nil)))) (by decide +kernel)
private theorem p1095477563 : Nat.Prime 1095477563 :=
  certified_prime (a:=2) (f:=[(2, 1), (547738781, 1)]) (.cons p2 (.cons p547738781 .nil)) (by decide +kernel)
private theorem p27386941 : Nat.Prime 27386941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (197, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p197 (.cons p331 .nil)))))) (by decide +kernel)
private theorem p1095477641 : Nat.Prime 1095477641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (27386941, 1)]) (.cons p2 (.cons p5 (.cons p27386941 .nil))) (by decide +kernel)
private theorem row8273 : Covered 8273 8274 :=
  one (certified_pair (j:=8273) (d:=39) p1095477563 p1095477641 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p58049 : Nat.Prime 58049 :=
  certified_prime (a:=3) (f:=[(2, 6), (907, 1)]) (.cons p2 (.cons p907 .nil)) (by decide +kernel)
private theorem p116099 : Nat.Prime 116099 :=
  certified_prime (a:=2) (f:=[(2, 1), (58049, 1)]) (.cons p2 (.cons p58049 .nil)) (by decide +kernel)
private theorem p1095742363 : Nat.Prime 1095742363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (13, 1), (116099, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p116099 .nil))))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p1095742441 : Nat.Prime 1095742441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (137, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p137 (.cons p1709 .nil)))))) (by decide +kernel)
private theorem row8274 : Covered 8274 8275 :=
  one (certified_pair (j:=8274) (d:=39) p1095742363 p1095742441 (by decide +kernel))
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p115151 : Nat.Prime 115151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1096007219 : Nat.Prime 1096007219 :=
  certified_prime (a:=2) (f:=[(2, 1), (4759, 1), (115151, 1)]) (.cons p2 (.cons p4759 (.cons p115151 .nil))) (by decide +kernel)
private theorem p515041 : Nat.Prime 515041 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1096007249 : Nat.Prime 1096007249 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (515041, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p515041 .nil)))) (by decide +kernel)
private theorem row8275 : Covered 8275 8276 :=
  one (certified_pair (j:=8275) (d:=15) p1096007219 p1096007249 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p49169 : Nat.Prime 49169 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p439 .nil))) (by decide +kernel)
private theorem p274068007 : Nat.Prime 274068007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (929, 1), (49169, 1)]) (.cons p2 (.cons p3 (.cons p929 (.cons p49169 .nil)))) (by decide +kernel)
private theorem p1096272029 : Nat.Prime 1096272029 :=
  certified_prime (a:=2) (f:=[(2, 2), (274068007, 1)]) (.cons p2 (.cons p274068007 .nil)) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2931209 : Nat.Prime 2931209 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (3079, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p3079 .nil)))) (by decide +kernel)
private theorem p1096272167 : Nat.Prime 1096272167 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (17, 1), (2931209, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p2931209 .nil)))) (by decide +kernel)
private theorem row8276 : Covered 8276 8277 :=
  one (certified_pair (j:=8276) (d:=69) p1096272029 p1096272167 (by decide +kernel))
private theorem p89939 : Nat.Prime 89939 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (233, 1)]) (.cons p2 (.cons p193 (.cons p233 .nil))) (by decide +kernel)
private theorem p1096536289 : Nat.Prime 1096536289 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (127, 1), (89939, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p89939 .nil)))) (by decide +kernel)
private theorem p9859 : Nat.Prime 9859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1096537699 : Nat.Prime 1096537699 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (37, 1), (167, 1), (9859, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p167 (.cons p9859 .nil))))) (by decide +kernel)
private theorem row8277 : Covered 8277 8278 :=
  one (certified_pair (j:=8277) (d:=705) p1096536289 p1096537699 (by decide +kernel))
private theorem p3945329 : Nat.Prime 3945329 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (71, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p71 (.cons p151 .nil)))) (by decide +kernel)
private theorem p1096801463 : Nat.Prime 1096801463 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (3945329, 1)]) (.cons p2 (.cons p139 (.cons p3945329 .nil))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p1096802381 : Nat.Prime 1096802381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (683, 1), (3491, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p683 (.cons p3491 .nil))))) (by decide +kernel)
private theorem row8278 : Covered 8278 8279 :=
  one (certified_pair (j:=8278) (d:=459) p1096801463 p1096802381 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2587421 : Nat.Prime 2587421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (19, 1), (619, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p619 .nil))))) (by decide +kernel)
private theorem p5174843 : Nat.Prime 5174843 :=
  certified_prime (a:=2) (f:=[(2, 1), (2587421, 1)]) (.cons p2 (.cons p2587421 .nil)) (by decide +kernel)
private theorem p1097066717 : Nat.Prime 1097066717 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (5174843, 1)]) (.cons p2 (.cons p53 (.cons p5174843 .nil))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1097067047 : Nat.Prime 1097067047 :=
  certified_prime (a:=5) (f:=[(2, 1), (283, 1), (1307, 1), (1483, 1)]) (.cons p2 (.cons p283 (.cons p1307 (.cons p1483 .nil)))) (by decide +kernel)
private theorem row8279 : Covered 8279 8280 :=
  one (certified_pair (j:=8279) (d:=165) p1097066717 p1097067047 (by decide +kernel))
private theorem p8467 : Nat.Prime 8467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p152407 : Nat.Prime 152407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8467, 1)]) (.cons p2 (.cons p3 (.cons p8467 .nil))) (by decide +kernel)
private theorem p914443 : Nat.Prime 914443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (152407, 1)]) (.cons p2 (.cons p3 (.cons p152407 .nil))) (by decide +kernel)
private theorem p9144431 : Nat.Prime 9144431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (914443, 1)]) (.cons p2 (.cons p5 (.cons p914443 .nil))) (by decide +kernel)
private theorem p182888621 : Nat.Prime 182888621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (9144431, 1)]) (.cons p2 (.cons p5 (.cons p9144431 .nil))) (by decide +kernel)
private theorem p1097331727 : Nat.Prime 1097331727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (182888621, 1)]) (.cons p2 (.cons p3 (.cons p182888621 .nil))) (by decide +kernel)
private theorem p6096289 : Nat.Prime 6096289 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (11, 1), (23, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p251 .nil))))) (by decide +kernel)
private theorem p1097332021 : Nat.Prime 1097332021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (6096289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6096289 .nil)))) (by decide +kernel)
private theorem row8280 : Covered 8280 8281 :=
  one (certified_pair (j:=8280) (d:=147) p1097331727 p1097332021 (by decide +kernel))
private theorem p212383 : Nat.Prime 212383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p849533 : Nat.Prime 849533 :=
  certified_prime (a:=2) (f:=[(2, 2), (212383, 1)]) (.cons p2 (.cons p212383 .nil)) (by decide +kernel)
private theorem p1097596637 : Nat.Prime 1097596637 :=
  certified_prime (a:=5) (f:=[(2, 2), (17, 1), (19, 1), (849533, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p849533 .nil)))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p10247 : Nat.Prime 10247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p47 (.cons p109 .nil))) (by decide +kernel)
private theorem p1097597159 : Nat.Prime 1097597159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (1093, 1), (10247, 1)]) (.cons p2 (.cons p7 (.cons p1093 (.cons p10247 .nil)))) (by decide +kernel)
private theorem row8281 : Covered 8281 8282 :=
  one (certified_pair (j:=8281) (d:=261) p1097596637 p1097597159 (by decide +kernel))
private theorem p583969 : Nat.Prime 583969 :=
  certified_prime (a:=41) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p54893087 : Nat.Prime 54893087 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (583969, 1)]) (.cons p2 (.cons p47 (.cons p583969 .nil))) (by decide +kernel)
private theorem p1097861741 : Nat.Prime 1097861741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (54893087, 1)]) (.cons p2 (.cons p5 (.cons p54893087 .nil))) (by decide +kernel)
private theorem p33809 : Nat.Prime 33809 :=
  certified_prime (a:=3) (f:=[(2, 4), (2113, 1)]) (.cons p2 (.cons p2113 .nil)) (by decide +kernel)
private theorem p67619 : Nat.Prime 67619 :=
  certified_prime (a:=2) (f:=[(2, 1), (33809, 1)]) (.cons p2 (.cons p33809 .nil)) (by decide +kernel)
private theorem p13388563 : Nat.Prime 13388563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (67619, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67619 .nil)))) (by decide +kernel)
private theorem p1097862167 : Nat.Prime 1097862167 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (13388563, 1)]) (.cons p2 (.cons p41 (.cons p13388563 .nil))) (by decide +kernel)
private theorem row8282 : Covered 8282 8283 :=
  one (certified_pair (j:=8282) (d:=213) p1097861741 p1097862167 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p183021131 : Nat.Prime 183021131 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (41, 1), (509, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p509 (.cons p877 .nil))))) (by decide +kernel)
private theorem p1098126787 : Nat.Prime 1098126787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (183021131, 1)]) (.cons p2 (.cons p3 (.cons p183021131 .nil))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p272353 : Nat.Prime 272353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p2837 .nil))) (by decide +kernel)
private theorem p1098127297 : Nat.Prime 1098127297 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (7, 1), (272353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p272353 .nil)))) (by decide +kernel)
private theorem row8283 : Covered 8283 8284 :=
  one (certified_pair (j:=8283) (d:=255) p1098126787 p1098127297 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p39047 : Nat.Prime 39047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2789, 1)]) (.cons p2 (.cons p7 (.cons p2789 .nil))) (by decide +kernel)
private theorem p1098392111 : Nat.Prime 1098392111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (29, 1), (97, 1), (39047, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p97 (.cons p39047 .nil))))) (by decide +kernel)
private theorem p7421569 : Nat.Prime 7421569 :=
  certified_prime (a:=37) (f:=[(2, 7), (3, 1), (7, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p251 .nil))))) (by decide +kernel)
private theorem p1098392213 : Nat.Prime 1098392213 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (7421569, 1)]) (.cons p2 (.cons p37 (.cons p7421569 .nil))) (by decide +kernel)
private theorem row8284 : Covered 8284 8285 :=
  one (certified_pair (j:=8284) (d:=51) p1098392111 p1098392213 (by decide +kernel))
private theorem p1098657281 : Nat.Prime 1098657281 :=
  certified_prime (a:=3) (f:=[(2, 9), (5, 1), (7, 1), (37, 1), (1657, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p1657 .nil))))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p549328673 : Nat.Prime 549328673 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (277, 1), (2137, 1)]) (.cons p2 (.cons p29 (.cons p277 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p1098657347 : Nat.Prime 1098657347 :=
  certified_prime (a:=2) (f:=[(2, 1), (549328673, 1)]) (.cons p2 (.cons p549328673 .nil)) (by decide +kernel)
private theorem row8285 : Covered 8285 8286 :=
  one (certified_pair (j:=8285) (d:=33) p1098657281 p1098657347 (by decide +kernel))
private theorem p487111 : Nat.Prime 487111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1249 .nil))))) (by decide +kernel)
private theorem p1098922417 : Nat.Prime 1098922417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (47, 1), (487111, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p487111 .nil)))) (by decide +kernel)
private theorem p485819 : Nat.Prime 485819 :=
  certified_prime (a:=2) (f:=[(2, 1), (449, 1), (541, 1)]) (.cons p2 (.cons p449 (.cons p541 .nil))) (by decide +kernel)
private theorem p1098922579 : Nat.Prime 1098922579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (485819, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p485819 .nil))))) (by decide +kernel)
private theorem row8286 : Covered 8286 8287 :=
  one (certified_pair (j:=8286) (d:=81) p1098922417 p1098922579 (by decide +kernel))
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p1099187417 : Nat.Prime 1099187417 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (683, 1), (5437, 1)]) (.cons p2 (.cons p37 (.cons p683 (.cons p5437 .nil)))) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1505737 : Nat.Prime 1505737 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (6971, 1)]) (.cons p2 (.cons p3 (.cons p6971 .nil))) (by decide +kernel)
private theorem p1099188011 : Nat.Prime 1099188011 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (73, 1), (1505737, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p1505737 .nil)))) (by decide +kernel)
private theorem row8287 : Covered 8287 8288 :=
  one (certified_pair (j:=8287) (d:=297) p1099187417 p1099188011 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p30697 : Nat.Prime 30697 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p1279 .nil))) (by decide +kernel)
private theorem p122789 : Nat.Prime 122789 :=
  certified_prime (a:=2) (f:=[(2, 2), (30697, 1)]) (.cons p2 (.cons p30697 .nil)) (by decide +kernel)
private theorem p1099452707 : Nat.Prime 1099452707 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (37, 1), (122789, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p122789 .nil)))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p25717 : Nat.Prime 25717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2143, 1)]) (.cons p2 (.cons p3 (.cons p2143 .nil))) (by decide +kernel)
private theorem p34357913 : Nat.Prime 34357913 :=
  certified_prime (a:=3) (f:=[(2, 3), (167, 1), (25717, 1)]) (.cons p2 (.cons p167 (.cons p25717 .nil))) (by decide +kernel)
private theorem p1099453217 : Nat.Prime 1099453217 :=
  certified_prime (a:=3) (f:=[(2, 5), (34357913, 1)]) (.cons p2 (.cons p34357913 .nil)) (by decide +kernel)
private theorem row8288 : Covered 8288 8289 :=
  one (certified_pair (j:=8288) (d:=255) p1099452707 p1099453217 (by decide +kernel))
private theorem p109621 : Nat.Prime 109621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p9646649 : Nat.Prime 9646649 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (109621, 1)]) (.cons p2 (.cons p11 (.cons p109621 .nil))) (by decide +kernel)
private theorem p1099717987 : Nat.Prime 1099717987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (9646649, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9646649 .nil)))) (by decide +kernel)
private theorem p18097 : Nat.Prime 18097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1099718497 : Nat.Prime 1099718497 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (211, 1), (18097, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p18097 .nil)))) (by decide +kernel)
private theorem row8289 : Covered 8289 8290 :=
  one (certified_pair (j:=8289) (d:=255) p1099717987 p1099718497 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p117269 : Nat.Prime 117269 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1543, 1)]) (.cons p2 (.cons p19 (.cons p1543 .nil))) (by decide +kernel)
private theorem p1099983221 : Nat.Prime 1099983221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (67, 1), (117269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p117269 .nil))))) (by decide +kernel)
private theorem p22501 : Nat.Prime 22501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p24443 : Nat.Prime 24443 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (101, 1)]) (.cons p2 (.cons p11 (.cons p101 .nil))) (by decide +kernel)
private theorem p1099983887 : Nat.Prime 1099983887 :=
  certified_prime (a:=5) (f:=[(2, 1), (22501, 1), (24443, 1)]) (.cons p2 (.cons p22501 (.cons p24443 .nil))) (by decide +kernel)
private theorem row8290 : Covered 8290 8291 :=
  one (certified_pair (j:=8290) (d:=333) p1099983221 p1099983887 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p396629 : Nat.Prime 396629 :=
  certified_prime (a:=2) (f:=[(2, 2), (229, 1), (433, 1)]) (.cons p2 (.cons p229 (.cons p433 .nil))) (by decide +kernel)
private theorem p1100248847 : Nat.Prime 1100248847 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (73, 1), (396629, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p396629 .nil)))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1100248949 : Nat.Prime 1100248949 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (823, 1), (5479, 1)]) (.cons p2 (.cons p61 (.cons p823 (.cons p5479 .nil)))) (by decide +kernel)
private theorem row8291 : Covered 8291 8292 :=
  one (certified_pair (j:=8291) (d:=51) p1100248847 p1100248949 (by decide +kernel))
private theorem p391921 : Nat.Prime 391921 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p61139677 : Nat.Prime 61139677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (391921, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p391921 .nil)))) (by decide +kernel)
private theorem p1100514187 : Nat.Prime 1100514187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61139677, 1)]) (.cons p2 (.cons p3 (.cons p61139677 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p75793 : Nat.Prime 75793 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p1579 .nil))) (by decide +kernel)
private theorem p1100514361 : Nat.Prime 1100514361 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 2), (75793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p75793 .nil))))) (by decide +kernel)
private theorem row8292 : Covered 8292 8293 :=
  one (certified_pair (j:=8292) (d:=87) p1100514187 p1100514361 (by decide +kernel))
private theorem p11007793 : Nat.Prime 11007793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (83, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p307 .nil)))) (by decide +kernel)
private theorem p1100779301 : Nat.Prime 1100779301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11007793, 1)]) (.cons p2 (.cons p5 (.cons p11007793 .nil))) (by decide +kernel)
private theorem p21893 : Nat.Prime 21893 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (421, 1)]) (.cons p2 (.cons p13 (.cons p421 .nil))) (by decide +kernel)
private theorem p55039003 : Nat.Prime 55039003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (419, 1), (21893, 1)]) (.cons p2 (.cons p3 (.cons p419 (.cons p21893 .nil)))) (by decide +kernel)
private theorem p550390031 : Nat.Prime 550390031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (55039003, 1)]) (.cons p2 (.cons p5 (.cons p55039003 .nil))) (by decide +kernel)
private theorem p1100780063 : Nat.Prime 1100780063 :=
  certified_prime (a:=5) (f:=[(2, 1), (550390031, 1)]) (.cons p2 (.cons p550390031 .nil)) (by decide +kernel)
private theorem row8293 : Covered 8293 8294 :=
  one (certified_pair (j:=8293) (d:=381) p1100779301 p1100780063 (by decide +kernel))
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1101044897 : Nat.Prime 1101044897 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 2), (53, 1), (13249, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p13249 .nil)))) (by decide +kernel)
private theorem p13807 : Nat.Prime 13807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p55229 : Nat.Prime 55229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13807, 1)]) (.cons p2 (.cons p13807 .nil)) (by decide +kernel)
private theorem p550522673 : Nat.Prime 550522673 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (89, 1), (55229, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p55229 .nil)))) (by decide +kernel)
private theorem p1101045347 : Nat.Prime 1101045347 :=
  certified_prime (a:=2) (f:=[(2, 1), (550522673, 1)]) (.cons p2 (.cons p550522673 .nil)) (by decide +kernel)
private theorem row8294 : Covered 8294 8295 :=
  one (certified_pair (j:=8294) (d:=225) p1101044897 p1101045347 (by decide +kernel))
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p80329 : Nat.Prime 80329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (3347, 1)]) (.cons p2 (.cons p3 (.cons p3347 .nil))) (by decide +kernel)
private theorem p1101310591 : Nat.Prime 1101310591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1), (80329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 (.cons p80329 .nil))))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1101310597 : Nat.Prime 1101310597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5531, 2)]) (.cons p2 (.cons p3 (.cons p5531 .nil))) (by decide +kernel)
private theorem row8295 : Covered 8295 8296 :=
  one (certified_pair (j:=8295) (d:=3) p1101310591 p1101310597 (by decide +kernel))
private theorem p13109 : Nat.Prime 13109 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (113, 1)]) (.cons p2 (.cons p29 (.cons p113 .nil))) (by decide +kernel)
private theorem p5296037 : Nat.Prime 5296037 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (13109, 1)]) (.cons p2 (.cons p101 (.cons p13109 .nil))) (by decide +kernel)
private theorem p42368297 : Nat.Prime 42368297 :=
  certified_prime (a:=3) (f:=[(2, 3), (5296037, 1)]) (.cons p2 (.cons p5296037 .nil)) (by decide +kernel)
private theorem p1101575723 : Nat.Prime 1101575723 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (42368297, 1)]) (.cons p2 (.cons p13 (.cons p42368297 .nil))) (by decide +kernel)
private theorem p192853 : Nat.Prime 192853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p487 .nil)))) (by decide +kernel)
private theorem p8099827 : Nat.Prime 8099827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (192853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p192853 .nil)))) (by decide +kernel)
private theorem p1101576473 : Nat.Prime 1101576473 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (8099827, 1)]) (.cons p2 (.cons p17 (.cons p8099827 .nil))) (by decide +kernel)
private theorem row8296 : Covered 8296 8297 :=
  one (certified_pair (j:=8296) (d:=375) p1101575723 p1101576473 (by decide +kernel))
private theorem p13697 : Nat.Prime 13697 :=
  certified_prime (a:=3) (f:=[(2, 7), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p1101841469 : Nat.Prime 1101841469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 2), (17, 1), (13697, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p13697 .nil))))) (by decide +kernel)
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p676807 : Nat.Prime 676807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (8677, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p8677 .nil)))) (by decide +kernel)
private theorem p550920899 : Nat.Prime 550920899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (676807, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p676807 .nil)))) (by decide +kernel)
private theorem p1101841799 : Nat.Prime 1101841799 :=
  certified_prime (a:=7) (f:=[(2, 1), (550920899, 1)]) (.cons p2 (.cons p550920899 .nil)) (by decide +kernel)
private theorem row8297 : Covered 8297 8298 :=
  one (certified_pair (j:=8297) (d:=165) p1101841469 p1101841799 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p7013 : Nat.Prime 7013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1753, 1)]) (.cons p2 (.cons p1753 .nil)) (by decide +kernel)
private theorem p183684497 : Nat.Prime 183684497 :=
  certified_prime (a:=3) (f:=[(2, 4), (1637, 1), (7013, 1)]) (.cons p2 (.cons p1637 (.cons p7013 .nil))) (by decide +kernel)
private theorem p1102106983 : Nat.Prime 1102106983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (183684497, 1)]) (.cons p2 (.cons p3 (.cons p183684497 .nil))) (by decide +kernel)
private theorem p235493 : Nat.Prime 235493 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (521, 1)]) (.cons p2 (.cons p113 (.cons p521 .nil))) (by decide +kernel)
private theorem p6122819 : Nat.Prime 6122819 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (235493, 1)]) (.cons p2 (.cons p13 (.cons p235493 .nil))) (by decide +kernel)
private theorem p1102107421 : Nat.Prime 1102107421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (6122819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6122819 .nil)))) (by decide +kernel)
private theorem row8298 : Covered 8298 8299 :=
  one (certified_pair (j:=8298) (d:=219) p1102106983 p1102107421 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p94543 : Nat.Prime 94543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p945431 : Nat.Prime 945431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (94543, 1)]) (.cons p2 (.cons p5 (.cons p94543 .nil))) (by decide +kernel)
private theorem p1102372547 : Nat.Prime 1102372547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (945431, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p945431 .nil)))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p593951 : Nat.Prime 593951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p1102373057 : Nat.Prime 1102373057 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (593951, 1)]) (.cons p2 (.cons p29 (.cons p593951 .nil))) (by decide +kernel)
private theorem row8299 : Covered 8299 8300 :=
  one (certified_pair (j:=8299) (d:=255) p1102372547 p1102373057 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p551319173 : Nat.Prime 551319173 :=
  certified_prime (a:=2) (f:=[(2, 2), (359, 1), (379, 1), (1013, 1)]) (.cons p2 (.cons p359 (.cons p379 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p1102638347 : Nat.Prime 1102638347 :=
  certified_prime (a:=2) (f:=[(2, 1), (551319173, 1)]) (.cons p2 (.cons p551319173 .nil)) (by decide +kernel)
private theorem p388253 : Nat.Prime 388253 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (3347, 1)]) (.cons p2 (.cons p29 (.cons p3347 .nil))) (by decide +kernel)
private theorem p1102638521 : Nat.Prime 1102638521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (71, 1), (388253, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p388253 .nil)))) (by decide +kernel)
private theorem row8300 : Covered 8300 8301 :=
  one (certified_pair (j:=8300) (d:=87) p1102638347 p1102638521 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p1102903993 : Nat.Prime 1102903993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (59, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 (.cons p2339 .nil))))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1102904203 : Nat.Prime 1102904203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (1327, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1327 (.cons p1951 .nil))))) (by decide +kernel)
private theorem row8301 : Covered 8301 8302 :=
  one (certified_pair (j:=8301) (d:=105) p1102903993 p1102904203 (by decide +kernel))
private theorem p405577 : Nat.Prime 405577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (43, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p131 .nil)))) (by decide +kernel)
private theorem p55158473 : Nat.Prime 55158473 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (405577, 1)]) (.cons p2 (.cons p17 (.cons p405577 .nil))) (by decide +kernel)
private theorem p1103169461 : Nat.Prime 1103169461 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (55158473, 1)]) (.cons p2 (.cons p5 (.cons p55158473 .nil))) (by decide +kernel)
private theorem p350881 : Nat.Prime 350881 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4210573 : Nat.Prime 4210573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (350881, 1)]) (.cons p2 (.cons p3 (.cons p350881 .nil))) (by decide +kernel)
private theorem p1103170127 : Nat.Prime 1103170127 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1), (4210573, 1)]) (.cons p2 (.cons p131 (.cons p4210573 .nil))) (by decide +kernel)
private theorem row8302 : Covered 8302 8303 :=
  one (certified_pair (j:=8302) (d:=333) p1103169461 p1103170127 (by decide +kernel))
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p18947 : Nat.Prime 18947 :=
  certified_prime (a:=2) (f:=[(2, 1), (9473, 1)]) (.cons p2 (.cons p9473 .nil)) (by decide +kernel)
private theorem p1103435387 : Nat.Prime 1103435387 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (787, 1), (18947, 1)]) (.cons p2 (.cons p37 (.cons p787 (.cons p18947 .nil)))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p39229 : Nat.Prime 39229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p467 .nil)))) (by decide +kernel)
private theorem p470749 : Nat.Prime 470749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (39229, 1)]) (.cons p2 (.cons p3 (.cons p39229 .nil))) (by decide +kernel)
private theorem p1103435657 : Nat.Prime 1103435657 :=
  certified_prime (a:=3) (f:=[(2, 3), (293, 1), (470749, 1)]) (.cons p2 (.cons p293 (.cons p470749 .nil))) (by decide +kernel)
private theorem row8303 : Covered 8303 8304 :=
  one (certified_pair (j:=8303) (d:=135) p1103435387 p1103435657 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1103700817 : Nat.Prime 1103700817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (23, 1), (61, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 (.cons p607 .nil))))) (by decide +kernel)
private theorem p359981 : Nat.Prime 359981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p439 .nil)))) (by decide +kernel)
private theorem p1103701747 : Nat.Prime 1103701747 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (73, 1), (359981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p359981 .nil))))) (by decide +kernel)
private theorem row8304 : Covered 8304 8305 :=
  one (certified_pair (j:=8304) (d:=465) p1103700817 p1103701747 (by decide +kernel))
private theorem p20011 : Nat.Prime 20011 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1103966849 : Nat.Prime 1103966849 :=
  certified_prime (a:=3) (f:=[(2, 7), (431, 1), (20011, 1)]) (.cons p2 (.cons p431 (.cons p20011 .nil))) (by decide +kernel)
private theorem p1103967299 : Nat.Prime 1103967299 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (19, 1), (37, 1), (223, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p223 (.cons p503 .nil)))))) (by decide +kernel)
private theorem row8305 : Covered 8305 8306 :=
  one (certified_pair (j:=8305) (d:=225) p1103966849 p1103967299 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p222269 : Nat.Prime 222269 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (307, 1)]) (.cons p2 (.cons p181 (.cons p307 .nil))) (by decide +kernel)
private theorem p276058099 : Nat.Prime 276058099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (222269, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p222269 .nil)))) (by decide +kernel)
private theorem p1104232397 : Nat.Prime 1104232397 :=
  certified_prime (a:=2) (f:=[(2, 2), (276058099, 1)]) (.cons p2 (.cons p276058099 .nil)) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p17123 : Nat.Prime 17123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1223, 1)]) (.cons p2 (.cons p7 (.cons p1223 .nil))) (by decide +kernel)
private theorem p205477 : Nat.Prime 205477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17123, 1)]) (.cons p2 (.cons p3 (.cons p17123 .nil))) (by decide +kernel)
private theorem p1104233399 : Nat.Prime 1104233399 :=
  certified_prime (a:=11) (f:=[(2, 1), (2687, 1), (205477, 1)]) (.cons p2 (.cons p2687 (.cons p205477 .nil))) (by decide +kernel)
private theorem row8306 : Covered 8306 8307 :=
  one (certified_pair (j:=8306) (d:=501) p1104232397 p1104233399 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p276401 : Nat.Prime 276401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p1104498397 : Nat.Prime 1104498397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (37, 1), (276401, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p276401 .nil)))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p257459 : Nat.Prime 257459 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (1181, 1)]) (.cons p2 (.cons p109 (.cons p1181 .nil))) (by decide +kernel)
private theorem p1104499111 : Nat.Prime 1104499111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (257459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p257459 .nil)))))) (by decide +kernel)
private theorem row8307 : Covered 8307 8308 :=
  one (certified_pair (j:=8307) (d:=357) p1104498397 p1104499111 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p30977 : Nat.Prime 30977 :=
  certified_prime (a:=3) (f:=[(2, 8), (11, 2)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p276190933 : Nat.Prime 276190933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (743, 1), (30977, 1)]) (.cons p2 (.cons p3 (.cons p743 (.cons p30977 .nil)))) (by decide +kernel)
private theorem p1104763733 : Nat.Prime 1104763733 :=
  certified_prime (a:=2) (f:=[(2, 2), (276190933, 1)]) (.cons p2 (.cons p276190933 .nil)) (by decide +kernel)
private theorem p1104765551 : Nat.Prime 1104765551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (47, 1), (239, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p239 (.cons p281 .nil)))))) (by decide +kernel)
private theorem row8308 : Covered 8308 8309 :=
  one (certified_pair (j:=8308) (d:=909) p1104763733 p1104765551 (by decide +kernel))
private theorem p18451 : Nat.Prime 18451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1105030391 : Nat.Prime 1105030391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (113, 1), (18451, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p113 (.cons p18451 .nil))))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p10937 : Nat.Prime 10937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1367, 1)]) (.cons p2 (.cons p1367 .nil)) (by decide +kernel)
private theorem p1105030733 : Nat.Prime 1105030733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (67, 1), (10937, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p67 (.cons p10937 .nil))))) (by decide +kernel)
private theorem row8309 : Covered 8309 8310 :=
  one (certified_pair (j:=8309) (d:=171) p1105030391 p1105030733 (by decide +kernel))
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p200671 : Nat.Prime 200671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6689 .nil)))) (by decide +kernel)
private theorem p1105295869 : Nat.Prime 1105295869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (17, 1), (200671, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p200671 .nil)))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p170887 : Nat.Prime 170887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p26316599 : Nat.Prime 26316599 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (170887, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p170887 .nil)))) (by decide +kernel)
private theorem p1105297159 : Nat.Prime 1105297159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (26316599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26316599 .nil)))) (by decide +kernel)
private theorem row8310 : Covered 8310 8311 :=
  one (certified_pair (j:=8310) (d:=645) p1105295869 p1105297159 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p11516273 : Nat.Prime 11516273 :=
  certified_prime (a:=3) (f:=[(2, 4), (353, 1), (2039, 1)]) (.cons p2 (.cons p353 (.cons p2039 .nil))) (by decide +kernel)
private theorem p23032547 : Nat.Prime 23032547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11516273, 1)]) (.cons p2 (.cons p11516273 .nil)) (by decide +kernel)
private theorem p138195283 : Nat.Prime 138195283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23032547, 1)]) (.cons p2 (.cons p3 (.cons p23032547 .nil))) (by decide +kernel)
private theorem p552781133 : Nat.Prime 552781133 :=
  certified_prime (a:=2) (f:=[(2, 2), (138195283, 1)]) (.cons p2 (.cons p138195283 .nil)) (by decide +kernel)
private theorem p1105562267 : Nat.Prime 1105562267 :=
  certified_prime (a:=2) (f:=[(2, 1), (552781133, 1)]) (.cons p2 (.cons p552781133 .nil)) (by decide +kernel)
private theorem p42043 : Nat.Prime 42043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p1105562729 : Nat.Prime 1105562729 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (173, 1), (42043, 1)]) (.cons p2 (.cons p19 (.cons p173 (.cons p42043 .nil)))) (by decide +kernel)
private theorem row8311 : Covered 8311 8312 :=
  one (certified_pair (j:=8311) (d:=231) p1105562267 p1105562729 (by decide +kernel))
private theorem p16262177 : Nat.Prime 16262177 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (19, 1), (3821, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p1105828037 : Nat.Prime 1105828037 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (16262177, 1)]) (.cons p2 (.cons p17 (.cons p16262177 .nil))) (by decide +kernel)
private theorem p1105828991 : Nat.Prime 1105828991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (419, 1), (1019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p419 (.cons p1019 .nil)))))) (by decide +kernel)
private theorem row8312 : Covered 8312 8313 :=
  one (certified_pair (j:=8312) (d:=477) p1105828037 p1105828991 (by decide +kernel))
private theorem p761773 : Nat.Prime 761773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p199 .nil))))) (by decide +kernel)
private theorem p1106094397 : Nat.Prime 1106094397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 2), (761773, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p761773 .nil)))) (by decide +kernel)
private theorem p5586337 : Nat.Prime 5586337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (17, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p163 .nil))))) (by decide +kernel)
private theorem p1106094727 : Nat.Prime 1106094727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (5586337, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5586337 .nil)))) (by decide +kernel)
private theorem row8313 : Covered 8313 8314 :=
  one (certified_pair (j:=8313) (d:=165) p1106094397 p1106094727 (by decide +kernel))
private theorem p79847 : Nat.Prime 79847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1106360033 : Nat.Prime 1106360033 :=
  certified_prime (a:=3) (f:=[(2, 5), (433, 1), (79847, 1)]) (.cons p2 (.cons p433 (.cons p79847 .nil))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1106361251 : Nat.Prime 1106361251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (719, 1), (1231, 1)]) (.cons p2 (.cons p5 (.cons p719 (.cons p1231 .nil)))) (by decide +kernel)
private theorem row8314 : Covered 8314 8315 :=
  one (certified_pair (j:=8314) (d:=609) p1106360033 p1106361251 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p448027 : Nat.Prime 448027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p839 .nil)))) (by decide +kernel)
private theorem p1106626691 : Nat.Prime 1106626691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (448027, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p448027 .nil))))) (by decide +kernel)
private theorem p1106626817 : Nat.Prime 1106626817 :=
  certified_prime (a:=3) (f:=[(2, 8), (137, 1), (139, 1), (227, 1)]) (.cons p2 (.cons p137 (.cons p139 (.cons p227 .nil)))) (by decide +kernel)
private theorem row8315 : Covered 8315 8316 :=
  one (certified_pair (j:=8315) (d:=63) p1106626691 p1106626817 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p161543 : Nat.Prime 161543 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 2), (59, 1)]) (.cons p2 (.cons p37 (.cons p59 .nil))) (by decide +kernel)
private theorem p184482107 : Nat.Prime 184482107 :=
  certified_prime (a:=2) (f:=[(2, 1), (571, 1), (161543, 1)]) (.cons p2 (.cons p571 (.cons p161543 .nil))) (by decide +kernel)
private theorem p1106892643 : Nat.Prime 1106892643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (184482107, 1)]) (.cons p2 (.cons p3 (.cons p184482107 .nil))) (by decide +kernel)
private theorem p3843379 : Nat.Prime 3843379 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p1106893153 : Nat.Prime 1106893153 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (3843379, 1)]) (.cons p2 (.cons p3 (.cons p3843379 .nil))) (by decide +kernel)
private theorem row8316 : Covered 8316 8317 :=
  one (certified_pair (j:=8316) (d:=255) p1106892643 p1106893153 (by decide +kernel))
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p165941 : Nat.Prime 165941 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (8297, 1)]) (.cons p2 (.cons p5 (.cons p8297 .nil))) (by decide +kernel)
private theorem p1991293 : Nat.Prime 1991293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (165941, 1)]) (.cons p2 (.cons p3 (.cons p165941 .nil))) (by decide +kernel)
private theorem p1107158909 : Nat.Prime 1107158909 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (1991293, 1)]) (.cons p2 (.cons p139 (.cons p1991293 .nil))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p5427251 : Nat.Prime 5427251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (17, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p32563507 : Nat.Prime 32563507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5427251, 1)]) (.cons p2 (.cons p3 (.cons p5427251 .nil))) (by decide +kernel)
private theorem p1107159239 : Nat.Prime 1107159239 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (32563507, 1)]) (.cons p2 (.cons p17 (.cons p32563507 .nil))) (by decide +kernel)
private theorem row8317 : Covered 8317 8318 :=
  one (certified_pair (j:=8317) (d:=165) p1107158909 p1107159239 (by decide +kernel))
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p34607017 : Nat.Prime 34607017 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (83, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p5791 .nil)))) (by decide +kernel)
private theorem p553712273 : Nat.Prime 553712273 :=
  certified_prime (a:=3) (f:=[(2, 4), (34607017, 1)]) (.cons p2 (.cons p34607017 .nil)) (by decide +kernel)
private theorem p1107424547 : Nat.Prime 1107424547 :=
  certified_prime (a:=2) (f:=[(2, 1), (553712273, 1)]) (.cons p2 (.cons p553712273 .nil)) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p1107426017 : Nat.Prime 1107426017 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (853, 1), (1399, 1)]) (.cons p2 (.cons p29 (.cons p853 (.cons p1399 .nil)))) (by decide +kernel)
private theorem row8318 : Covered 8318 8319 :=
  one (certified_pair (j:=8318) (d:=735) p1107424547 p1107426017 (by decide +kernel))
private theorem p11538451 : Nat.Prime 11538451 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 4), (5, 2), (7, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p1107691297 : Nat.Prime 1107691297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11538451, 1)]) (.cons p2 (.cons p3 (.cons p11538451 .nil))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1107691747 : Nat.Prime 1107691747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 4), (17, 1), (4523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p4523 .nil))))) (by decide +kernel)
private theorem row8319 : Covered 8319 8320 :=
  one (certified_pair (j:=8319) (d:=225) p1107691297 p1107691747 (by decide +kernel))
private theorem p17333 : Nat.Prime 17333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p619 .nil))) (by decide +kernel)
private theorem p34667 : Nat.Prime 34667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17333, 1)]) (.cons p2 (.cons p17333 .nil)) (by decide +kernel)
private theorem p2357357 : Nat.Prime 2357357 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (34667, 1)]) (.cons p2 (.cons p17 (.cons p34667 .nil))) (by decide +kernel)
private theorem p1107957791 : Nat.Prime 1107957791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (47, 1), (2357357, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p2357357 .nil)))) (by decide +kernel)
private theorem p1107957797 : Nat.Prime 1107957797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (17, 2), (89, 2)]) (.cons p2 (.cons p11 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem row8320 : Covered 8320 8321 :=
  one (certified_pair (j:=8320) (d:=3) p1107957791 p1107957797 (by decide +kernel))
private theorem p2626121 : Nat.Prime 2626121 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (83, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p113 .nil))))) (by decide +kernel)
private theorem p1108223063 : Nat.Prime 1108223063 :=
  certified_prime (a:=5) (f:=[(2, 1), (211, 1), (2626121, 1)]) (.cons p2 (.cons p211 (.cons p2626121 .nil))) (by decide +kernel)
private theorem p194017 : Nat.Prime 194017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p47 .nil)))) (by decide +kernel)
private theorem p39579469 : Nat.Prime 39579469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (194017, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p194017 .nil)))) (by decide +kernel)
private theorem p1108225133 : Nat.Prime 1108225133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (39579469, 1)]) (.cons p2 (.cons p7 (.cons p39579469 .nil))) (by decide +kernel)
private theorem row8321 : Covered 8321 8322 :=
  one (certified_pair (j:=8321) (d:=1035) p1108223063 p1108225133 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2463311 : Nat.Prime 2463311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (313, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p787 .nil)))) (by decide +kernel)
private theorem p1108489951 : Nat.Prime 1108489951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (2463311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2463311 .nil)))) (by decide +kernel)
private theorem p20899 : Nat.Prime 20899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p208991 : Nat.Prime 208991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (20899, 1)]) (.cons p2 (.cons p5 (.cons p20899 .nil))) (by decide +kernel)
private theorem p417983 : Nat.Prime 417983 :=
  certified_prime (a:=5) (f:=[(2, 1), (208991, 1)]) (.cons p2 (.cons p208991 .nil)) (by decide +kernel)
private theorem p1108490917 : Nat.Prime 1108490917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (417983, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p417983 .nil))))) (by decide +kernel)
private theorem row8322 : Covered 8322 8323 :=
  one (certified_pair (j:=8322) (d:=483) p1108489951 p1108490917 (by decide +kernel))
private theorem p16427 : Nat.Prime 16427 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p43 (.cons p191 .nil))) (by decide +kernel)
private theorem p1108756793 : Nat.Prime 1108756793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (59, 1), (16427, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p59 (.cons p16427 .nil))))) (by decide +kernel)
private theorem p2262769 : Nat.Prime 2262769 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p59 .nil))))) (by decide +kernel)
private theorem p1108756811 : Nat.Prime 1108756811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (2262769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2262769 .nil)))) (by decide +kernel)
private theorem row8323 : Covered 8323 8324 :=
  one (certified_pair (j:=8323) (d:=9) p1108756793 p1108756811 (by decide +kernel))
private theorem p1109022881 : Nat.Prime 1109022881 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 2), (17, 1), (53, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p53 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p36529 : Nat.Prime 36529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p365291 : Nat.Prime 365291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (36529, 1)]) (.cons p2 (.cons p5 (.cons p36529 .nil))) (by decide +kernel)
private theorem p24109207 : Nat.Prime 24109207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (365291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p365291 .nil)))) (by decide +kernel)
private theorem p1109023523 : Nat.Prime 1109023523 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (24109207, 1)]) (.cons p2 (.cons p23 (.cons p24109207 .nil))) (by decide +kernel)
private theorem row8324 : Covered 8324 8325 :=
  one (certified_pair (j:=8324) (d:=321) p1109022881 p1109023523 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p8403709 : Nat.Prime 8403709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (211, 1), (3319, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p3319 .nil)))) (by decide +kernel)
private theorem p1109289589 : Nat.Prime 1109289589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (8403709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8403709 .nil)))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1109289679 : Nat.Prime 1109289679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (23, 1), (31, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p31 (.cons p2179 .nil))))))) (by decide +kernel)
private theorem row8325 : Covered 8325 8326 :=
  one (certified_pair (j:=8325) (d:=45) p1109289589 p1109289679 (by decide +kernel))
private theorem p19813489 : Nat.Prime 19813489 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (23, 1), (131, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p131 (.cons p137 .nil))))) (by decide +kernel)
private theorem p554777693 : Nat.Prime 554777693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19813489, 1)]) (.cons p2 (.cons p7 (.cons p19813489 .nil))) (by decide +kernel)
private theorem p1109555387 : Nat.Prime 1109555387 :=
  certified_prime (a:=2) (f:=[(2, 1), (554777693, 1)]) (.cons p2 (.cons p554777693 .nil)) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p116257 : Nat.Prime 116257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1109556809 : Nat.Prime 1109556809 :=
  certified_prime (a:=3) (f:=[(2, 3), (1193, 1), (116257, 1)]) (.cons p2 (.cons p1193 (.cons p116257 .nil))) (by decide +kernel)
private theorem row8326 : Covered 8326 8327 :=
  one (certified_pair (j:=8326) (d:=711) p1109555387 p1109556809 (by decide +kernel))
private theorem p20981 : Nat.Prime 20981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p125887 : Nat.Prime 125887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (20981, 1)]) (.cons p2 (.cons p3 (.cons p20981 .nil))) (by decide +kernel)
private theorem p503549 : Nat.Prime 503549 :=
  certified_prime (a:=2) (f:=[(2, 2), (125887, 1)]) (.cons p2 (.cons p125887 .nil)) (by decide +kernel)
private theorem p1109821997 : Nat.Prime 1109821997 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (29, 1), (503549, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p503549 .nil)))) (by decide +kernel)
private theorem p15854617 : Nat.Prime 15854617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (43, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p569 .nil)))) (by decide +kernel)
private theorem p1109823191 : Nat.Prime 1109823191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (15854617, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p15854617 .nil)))) (by decide +kernel)
private theorem row8327 : Covered 8327 8328 :=
  one (certified_pair (j:=8327) (d:=597) p1109821997 p1109823191 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p140269 : Nat.Prime 140269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11689, 1)]) (.cons p2 (.cons p3 (.cons p11689 .nil))) (by decide +kernel)
private theorem p1110088867 : Nat.Prime 1110088867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1319, 1), (140269, 1)]) (.cons p2 (.cons p3 (.cons p1319 (.cons p140269 .nil)))) (by decide +kernel)
private theorem p1110089377 : Nat.Prime 1110089377 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (11, 1), (29, 1), (43, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p43 (.cons p281 .nil)))))) (by decide +kernel)
private theorem row8328 : Covered 8328 8329 :=
  one (certified_pair (j:=8328) (d:=255) p1110088867 p1110089377 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12617677 : Nat.Prime 12617677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (463, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p757 .nil)))) (by decide +kernel)
private theorem p1110355577 : Nat.Prime 1110355577 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (12617677, 1)]) (.cons p2 (.cons p11 (.cons p12617677 .nil))) (by decide +kernel)
private theorem p214189 : Nat.Prime 214189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p138794473 : Nat.Prime 138794473 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (214189, 1)]) (.cons p2 (.cons p3 (.cons p214189 .nil))) (by decide +kernel)
private theorem p555177893 : Nat.Prime 555177893 :=
  certified_prime (a:=2) (f:=[(2, 2), (138794473, 1)]) (.cons p2 (.cons p138794473 .nil)) (by decide +kernel)
private theorem p1110355787 : Nat.Prime 1110355787 :=
  certified_prime (a:=2) (f:=[(2, 1), (555177893, 1)]) (.cons p2 (.cons p555177893 .nil)) (by decide +kernel)
private theorem row8329 : Covered 8329 8330 :=
  one (certified_pair (j:=8329) (d:=105) p1110355577 p1110355787 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p41999 : Nat.Prime 41999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1110621557 : Nat.Prime 1110621557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (601, 1), (41999, 1)]) (.cons p2 (.cons p11 (.cons p601 (.cons p41999 .nil)))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p1110622991 : Nat.Prime 1110622991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (89, 1), (269, 1), (4639, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p269 (.cons p4639 .nil))))) (by decide +kernel)
private theorem row8330 : Covered 8330 8331 :=
  one (certified_pair (j:=8330) (d:=717) p1110621557 p1110622991 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12829 : Nat.Prime 12829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p1110888769 : Nat.Prime 1110888769 :=
  certified_prime (a:=29) (f:=[(2, 6), (3, 1), (11, 1), (41, 1), (12829, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p12829 .nil))))) (by decide +kernel)
private theorem p1582463 : Nat.Prime 1582463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (61, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 (.cons p109 .nil))))) (by decide +kernel)
private theorem p1110889027 : Nat.Prime 1110889027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (1582463, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1582463 .nil)))) (by decide +kernel)
private theorem row8331 : Covered 8331 8332 :=
  one (certified_pair (j:=8331) (d:=129) p1110888769 p1110889027 (by decide +kernel))
private theorem p80251 : Nat.Prime 80251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1111155347 : Nat.Prime 1111155347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (43, 1), (80251, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p43 (.cons p80251 .nil))))) (by decide +kernel)
private theorem p1111155761 : Nat.Prime 1111155761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (13, 1), (23, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p23 (.cons p41 (.cons p103 .nil))))))) (by decide +kernel)
private theorem row8332 : Covered 8332 8333 :=
  one (certified_pair (j:=8332) (d:=207) p1111155347 p1111155761 (by decide +kernel))
private theorem p23789 : Nat.Prime 23789 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (313, 1)]) (.cons p2 (.cons p19 (.cons p313 .nil))) (by decide +kernel)
private theorem p555711041 : Nat.Prime 555711041 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (73, 1), (23789, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p23789 .nil)))) (by decide +kernel)
private theorem p1111422083 : Nat.Prime 1111422083 :=
  certified_prime (a:=2) (f:=[(2, 1), (555711041, 1)]) (.cons p2 (.cons p555711041 .nil)) (by decide +kernel)
private theorem p15787 : Nat.Prime 15787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p63149 : Nat.Prime 63149 :=
  certified_prime (a:=2) (f:=[(2, 2), (15787, 1)]) (.cons p2 (.cons p15787 .nil)) (by decide +kernel)
private theorem p1111422401 : Nat.Prime 1111422401 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (11, 1), (63149, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p63149 .nil)))) (by decide +kernel)
private theorem row8333 : Covered 8333 8334 :=
  one (certified_pair (j:=8333) (d:=159) p1111422083 p1111422401 (by decide +kernel))
private theorem p382813 : Nat.Prime 382813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p73 .nil))))) (by decide +kernel)
private theorem p1111688953 : Nat.Prime 1111688953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 2), (382813, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p382813 .nil)))) (by decide +kernel)
private theorem p756251 : Nat.Prime 756251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 5), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p1111688971 : Nat.Prime 1111688971 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (756251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p756251 .nil))))) (by decide +kernel)
private theorem row8334 : Covered 8334 8335 :=
  one (certified_pair (j:=8334) (d:=9) p1111688953 p1111688971 (by decide +kernel))
private theorem p27947 : Nat.Prime 27947 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (157, 1)]) (.cons p2 (.cons p89 (.cons p157 .nil))) (by decide +kernel)
private theorem p1111955237 : Nat.Prime 1111955237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (29, 1), (27947, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p27947 .nil)))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1111956191 : Nat.Prime 1111956191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (37, 1), (61, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p61 (.cons p2593 .nil)))))) (by decide +kernel)
private theorem row8335 : Covered 8335 8336 :=
  one (certified_pair (j:=8335) (d:=477) p1111955237 p1111956191 (by decide +kernel))
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p59707 : Nat.Prime 59707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1112221997 : Nat.Prime 1112221997 :=
  certified_prime (a:=2) (f:=[(2, 2), (4657, 1), (59707, 1)]) (.cons p2 (.cons p4657 (.cons p59707 .nil))) (by decide +kernel)
private theorem p507401 : Nat.Prime 507401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (43, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p278055749 : Nat.Prime 278055749 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (507401, 1)]) (.cons p2 (.cons p137 (.cons p507401 .nil))) (by decide +kernel)
private theorem p556111499 : Nat.Prime 556111499 :=
  certified_prime (a:=2) (f:=[(2, 1), (278055749, 1)]) (.cons p2 (.cons p278055749 .nil)) (by decide +kernel)
private theorem p1112222999 : Nat.Prime 1112222999 :=
  certified_prime (a:=17) (f:=[(2, 1), (556111499, 1)]) (.cons p2 (.cons p556111499 .nil)) (by decide +kernel)
private theorem row8336 : Covered 8336 8337 :=
  one (certified_pair (j:=8336) (d:=501) p1112221997 p1112222999 (by decide +kernel))
private theorem p1112488609 : Nat.Prime 1112488609 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (19, 1), (89, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p1144537 : Nat.Prime 1144537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (103, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p463 .nil)))) (by decide +kernel)
private theorem p20601667 : Nat.Prime 20601667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1144537, 1)]) (.cons p2 (.cons p3 (.cons p1144537 .nil))) (by decide +kernel)
private theorem p1112490019 : Nat.Prime 1112490019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (20601667, 1)]) (.cons p2 (.cons p3 (.cons p20601667 .nil))) (by decide +kernel)
private theorem row8337 : Covered 8337 8338 :=
  one (certified_pair (j:=8337) (d:=705) p1112488609 p1112490019 (by decide +kernel))
private theorem p476351 : Nat.Prime 476351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (1361, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p1112755937 : Nat.Prime 1112755937 :=
  certified_prime (a:=3) (f:=[(2, 5), (73, 1), (476351, 1)]) (.cons p2 (.cons p73 (.cons p476351 .nil))) (by decide +kernel)
private theorem p667921 : Nat.Prime 667921 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1112756387 : Nat.Prime 1112756387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (667921, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p667921 .nil)))) (by decide +kernel)
private theorem row8338 : Covered 8338 8339 :=
  one (certified_pair (j:=8338) (d:=225) p1112755937 p1112756387 (by decide +kernel))
private theorem p55813 : Nat.Prime 55813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4651, 1)]) (.cons p2 (.cons p3 (.cons p4651 .nil))) (by decide +kernel)
private theorem p1113022847 : Nat.Prime 1113022847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (59, 1), (55813, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p55813 .nil)))) (by decide +kernel)
private theorem p23599 : Nat.Prime 23599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1113023237 : Nat.Prime 1113023237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (907, 1), (23599, 1)]) (.cons p2 (.cons p13 (.cons p907 (.cons p23599 .nil)))) (by decide +kernel)
private theorem row8339 : Covered 8339 8340 :=
  one (certified_pair (j:=8339) (d:=195) p1113022847 p1113023237 (by decide +kernel))
private theorem p7731179 : Nat.Prime 7731179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (107, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p107 (.cons p397 .nil))))) (by decide +kernel)
private theorem p1113289777 : Nat.Prime 1113289777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7731179, 1)]) (.cons p2 (.cons p3 (.cons p7731179 .nil))) (by decide +kernel)
private theorem p95153 : Nat.Prime 95153 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (313, 1)]) (.cons p2 (.cons p19 (.cons p313 .nil))) (by decide +kernel)
private theorem p37109671 : Nat.Prime 37109671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (95153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p95153 .nil))))) (by decide +kernel)
private theorem p1113290131 : Nat.Prime 1113290131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (37109671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37109671 .nil)))) (by decide +kernel)
private theorem row8340 : Covered 8340 8341 :=
  one (certified_pair (j:=8340) (d:=177) p1113289777 p1113290131 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p24671 : Nat.Prime 24671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2467, 1)]) (.cons p2 (.cons p5 (.cons p2467 .nil))) (by decide +kernel)
private theorem p197369 : Nat.Prime 197369 :=
  certified_prime (a:=3) (f:=[(2, 3), (24671, 1)]) (.cons p2 (.cons p24671 .nil)) (by decide +kernel)
private theorem p1113555899 : Nat.Prime 1113555899 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (31, 1), (197369, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p197369 .nil))))) (by decide +kernel)
private theorem p210901 : Nat.Prime 210901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p2109011 : Nat.Prime 2109011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (210901, 1)]) (.cons p2 (.cons p5 (.cons p210901 .nil))) (by decide +kernel)
private theorem p12654067 : Nat.Prime 12654067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2109011, 1)]) (.cons p2 (.cons p3 (.cons p2109011 .nil))) (by decide +kernel)
private theorem p1113557897 : Nat.Prime 1113557897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (12654067, 1)]) (.cons p2 (.cons p11 (.cons p12654067 .nil))) (by decide +kernel)
private theorem row8341 : Covered 8341 8342 :=
  one (certified_pair (j:=8341) (d:=999) p1113555899 p1113557897 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p25523 : Nat.Prime 25523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1823, 1)]) (.cons p2 (.cons p7 (.cons p1823 .nil))) (by decide +kernel)
private theorem p1113823721 : Nat.Prime 1113823721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1091, 1), (25523, 1)]) (.cons p2 (.cons p5 (.cons p1091 (.cons p25523 .nil)))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p17497 : Nat.Prime 17497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 7)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1113824027 : Nat.Prime 1113824027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4547, 1), (17497, 1)]) (.cons p2 (.cons p7 (.cons p4547 (.cons p17497 .nil)))) (by decide +kernel)
private theorem row8342 : Covered 8342 8343 :=
  one (certified_pair (j:=8342) (d:=153) p1113823721 p1113824027 (by decide +kernel))
private theorem p30946961 : Nat.Prime 30946961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 2), (23, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p139 .nil))))) (by decide +kernel)
private theorem p185681767 : Nat.Prime 185681767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (30946961, 1)]) (.cons p2 (.cons p3 (.cons p30946961 .nil))) (by decide +kernel)
private theorem p1114090603 : Nat.Prime 1114090603 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (185681767, 1)]) (.cons p2 (.cons p3 (.cons p185681767 .nil))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p102023 : Nat.Prime 102023 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1759, 1)]) (.cons p2 (.cons p29 (.cons p1759 .nil))) (by decide +kernel)
private theorem p1114091161 : Nat.Prime 1114091161 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (102023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p102023 .nil)))))) (by decide +kernel)
private theorem row8343 : Covered 8343 8344 :=
  one (certified_pair (j:=8343) (d:=279) p1114090603 p1114091161 (by decide +kernel))
private theorem p8986751 : Nat.Prime 8986751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (103, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p349 .nil)))) (by decide +kernel)
private theorem p17973503 : Nat.Prime 17973503 :=
  certified_prime (a:=5) (f:=[(2, 1), (8986751, 1)]) (.cons p2 (.cons p8986751 .nil)) (by decide +kernel)
private theorem p1114357187 : Nat.Prime 1114357187 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (17973503, 1)]) (.cons p2 (.cons p31 (.cons p17973503 .nil))) (by decide +kernel)
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1114358657 : Nat.Prime 1114358657 :=
  certified_prime (a:=3) (f:=[(2, 7), (1307, 1), (6661, 1)]) (.cons p2 (.cons p1307 (.cons p6661 .nil))) (by decide +kernel)
private theorem row8344 : Covered 8344 8345 :=
  one (certified_pair (j:=8344) (d:=735) p1114357187 p1114358657 (by decide +kernel))
private theorem p35771 : Nat.Prime 35771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1114624361 : Nat.Prime 1114624361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (41, 1), (35771, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 (.cons p35771 .nil))))) (by decide +kernel)
private theorem p193243 : Nat.Prime 193243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p107 .nil))))) (by decide +kernel)
private theorem p557312813 : Nat.Prime 557312813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (103, 1), (193243, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p193243 .nil)))) (by decide +kernel)
private theorem p1114625627 : Nat.Prime 1114625627 :=
  certified_prime (a:=2) (f:=[(2, 1), (557312813, 1)]) (.cons p2 (.cons p557312813 .nil)) (by decide +kernel)
private theorem row8345 : Covered 8345 8346 :=
  one (certified_pair (j:=8345) (d:=633) p1114624361 p1114625627 (by decide +kernel))
private theorem p5806729 : Nat.Prime 5806729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 5), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1114891969 : Nat.Prime 1114891969 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (5806729, 1)]) (.cons p2 (.cons p3 (.cons p5806729 .nil))) (by decide +kernel)
private theorem p8848351 : Nat.Prime 8848351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (53, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1114892227 : Nat.Prime 1114892227 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (8848351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8848351 .nil)))) (by decide +kernel)
private theorem row8346 : Covered 8346 8347 :=
  one (certified_pair (j:=8346) (d:=129) p1114891969 p1114892227 (by decide +kernel))
private theorem p21433 : Nat.Prime 21433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1115158991 : Nat.Prime 1115158991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (43, 1), (21433, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 (.cons p21433 .nil))))) (by decide +kernel)
private theorem p1115159477 : Nat.Prime 1115159477 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (197, 1), (211, 1), (353, 1)]) (.cons p2 (.cons p19 (.cons p197 (.cons p211 (.cons p353 .nil))))) (by decide +kernel)
private theorem row8347 : Covered 8347 8348 :=
  one (certified_pair (j:=8347) (d:=243) p1115158991 p1115159477 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p23567 : Nat.Prime 23567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11783, 1)]) (.cons p2 (.cons p11783 .nil)) (by decide +kernel)
private theorem p1115426111 : Nat.Prime 1115426111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4733, 1), (23567, 1)]) (.cons p2 (.cons p5 (.cons p4733 (.cons p23567 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1115426693 : Nat.Prime 1115426693 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (811, 1), (18097, 1)]) (.cons p2 (.cons p19 (.cons p811 (.cons p18097 .nil)))) (by decide +kernel)
private theorem row8348 : Covered 8348 8349 :=
  one (certified_pair (j:=8348) (d:=291) p1115426111 p1115426693 (by decide +kernel))
private theorem p1115693263 : Nat.Prime 1115693263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (109, 1), (173, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p109 (.cons p173 .nil))))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p180533 : Nat.Prime 180533 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (373, 1)]) (.cons p2 (.cons p11 (.cons p373 .nil))) (by decide +kernel)
private theorem p1115693941 : Nat.Prime 1115693941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (103, 1), (180533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p180533 .nil))))) (by decide +kernel)
private theorem row8349 : Covered 8349 8350 :=
  one (certified_pair (j:=8349) (d:=339) p1115693263 p1115693941 (by decide +kernel))
private theorem p1115960711 : Nat.Prime 1115960711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (67, 1), (103, 2), (157, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p103 (.cons p157 .nil))))) (by decide +kernel)
private theorem p1115960957 : Nat.Prime 1115960957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (199, 1), (233, 1), (547, 1)]) (.cons p2 (.cons p11 (.cons p199 (.cons p233 (.cons p547 .nil))))) (by decide +kernel)
private theorem row8350 : Covered 8350 8351 :=
  one (certified_pair (j:=8350) (d:=123) p1115960711 p1115960957 (by decide +kernel))
private theorem p8720531 : Nat.Prime 8720531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (13, 1), (37, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1116227969 : Nat.Prime 1116227969 :=
  certified_prime (a:=3) (f:=[(2, 7), (8720531, 1)]) (.cons p2 (.cons p8720531 .nil)) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p1116228227 : Nat.Prime 1116228227 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (397, 1), (3217, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p397 (.cons p3217 .nil))))) (by decide +kernel)
private theorem row8351 : Covered 8351 8352 :=
  one (certified_pair (j:=8351) (d:=129) p1116227969 p1116228227 (by decide +kernel))
private theorem p21269 : Nat.Prime 21269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (409, 1)]) (.cons p2 (.cons p13 (.cons p409 .nil))) (by decide +kernel)
private theorem p1116494887 : Nat.Prime 1116494887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (673, 1), (21269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p673 (.cons p21269 .nil))))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1116495901 : Nat.Prime 1116495901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 2), (13, 1), (23, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p461 .nil)))))) (by decide +kernel)
private theorem row8352 : Covered 8352 8353 :=
  one (certified_pair (j:=8352) (d:=507) p1116494887 p1116495901 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p1116762287 : Nat.Prime 1116762287 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2473, 1), (9817, 1)]) (.cons p2 (.cons p23 (.cons p2473 (.cons p9817 .nil)))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7545697 : Nat.Prime 7545697 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (83, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p947 .nil)))) (by decide +kernel)
private theorem p1116763157 : Nat.Prime 1116763157 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (7545697, 1)]) (.cons p2 (.cons p37 (.cons p7545697 .nil))) (by decide +kernel)
private theorem row8353 : Covered 8353 8354 :=
  one (certified_pair (j:=8353) (d:=435) p1116762287 p1116763157 (by decide +kernel))
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p1117030001 : Nat.Prime 1117030001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 4), (37, 1), (3019, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p361967 : Nat.Prime 361967 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (16453, 1)]) (.cons p2 (.cons p11 (.cons p16453 .nil))) (by decide +kernel)
private theorem p1117030163 : Nat.Prime 1117030163 :=
  certified_prime (a:=2) (f:=[(2, 1), (1543, 1), (361967, 1)]) (.cons p2 (.cons p1543 (.cons p361967 .nil))) (by decide +kernel)
private theorem row8354 : Covered 8354 8355 :=
  one (certified_pair (j:=8354) (d:=81) p1117030001 p1117030163 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p19991 : Nat.Prime 19991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1999, 1)]) (.cons p2 (.cons p5 (.cons p1999 .nil))) (by decide +kernel)
private theorem p1117296991 : Nat.Prime 1117296991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (23, 1), (19991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p19991 .nil))))) (by decide +kernel)
private theorem p1117297957 : Nat.Prime 1117297957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (101, 1), (149, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p101 (.cons p149 (.cons p269 .nil)))))) (by decide +kernel)
private theorem row8355 : Covered 8355 8356 :=
  one (certified_pair (j:=8355) (d:=483) p1117296991 p1117297957 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p428843 : Nat.Prime 428843 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (12613, 1)]) (.cons p2 (.cons p17 (.cons p12613 .nil))) (by decide +kernel)
private theorem p1117564859 : Nat.Prime 1117564859 :=
  certified_prime (a:=2) (f:=[(2, 1), (1303, 1), (428843, 1)]) (.cons p2 (.cons p1303 (.cons p428843 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p1117564937 : Nat.Prime 1117564937 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (157, 1), (9173, 1)]) (.cons p2 (.cons p97 (.cons p157 (.cons p9173 .nil)))) (by decide +kernel)
private theorem row8356 : Covered 8356 8357 :=
  one (certified_pair (j:=8356) (d:=39) p1117564859 p1117564937 (by decide +kernel))
private theorem p28051 : Nat.Prime 28051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1117832351 : Nat.Prime 1117832351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (797, 1), (28051, 1)]) (.cons p2 (.cons p5 (.cons p797 (.cons p28051 .nil)))) (by decide +kernel)
private theorem p1117832357 : Nat.Prime 1117832357 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 2), (229, 2)]) (.cons p2 (.cons p73 (.cons p229 .nil))) (by decide +kernel)
private theorem row8357 : Covered 8357 8358 :=
  one (certified_pair (j:=8357) (d:=3) p1117832351 p1117832357 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p1118099581 : Nat.Prime 1118099581 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (251, 1), (5711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p251 (.cons p5711 .nil)))))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1118100103 : Nat.Prime 1118100103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (4451, 1), (5981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4451 (.cons p5981 .nil))))) (by decide +kernel)
private theorem row8358 : Covered 8358 8359 :=
  one (certified_pair (j:=8358) (d:=261) p1118099581 p1118100103 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p899009 : Nat.Prime 899009 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (1277, 1)]) (.cons p2 (.cons p11 (.cons p1277 .nil))) (by decide +kernel)
private theorem p1118367197 : Nat.Prime 1118367197 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (899009, 1)]) (.cons p2 (.cons p311 (.cons p899009 .nil))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1659299 : Nat.Prime 1659299 :=
  certified_prime (a:=2) (f:=[(2, 1), (359, 1), (2311, 1)]) (.cons p2 (.cons p359 (.cons p2311 .nil))) (by decide +kernel)
private theorem p1118367527 : Nat.Prime 1118367527 :=
  certified_prime (a:=5) (f:=[(2, 1), (337, 1), (1659299, 1)]) (.cons p2 (.cons p337 (.cons p1659299 .nil))) (by decide +kernel)
private theorem row8359 : Covered 8359 8360 :=
  one (certified_pair (j:=8359) (d:=165) p1118367197 p1118367527 (by decide +kernel))
private theorem p279658649 : Nat.Prime 279658649 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (61, 1), (89, 1), (137, 1)]) (.cons p2 (.cons p47 (.cons p61 (.cons p89 (.cons p137 .nil))))) (by decide +kernel)
private theorem p559317299 : Nat.Prime 559317299 :=
  certified_prime (a:=2) (f:=[(2, 1), (279658649, 1)]) (.cons p2 (.cons p279658649 .nil)) (by decide +kernel)
private theorem p1118634599 : Nat.Prime 1118634599 :=
  certified_prime (a:=11) (f:=[(2, 1), (559317299, 1)]) (.cons p2 (.cons p559317299 .nil)) (by decide +kernel)
private theorem p391679 : Nat.Prime 391679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (101, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p277 .nil)))) (by decide +kernel)
private theorem p279658807 : Nat.Prime 279658807 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (391679, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p391679 .nil))))) (by decide +kernel)
private theorem p1118635229 : Nat.Prime 1118635229 :=
  certified_prime (a:=2) (f:=[(2, 2), (279658807, 1)]) (.cons p2 (.cons p279658807 .nil)) (by decide +kernel)
private theorem row8360 : Covered 8360 8361 :=
  one (certified_pair (j:=8360) (d:=315) p1118634599 p1118635229 (by decide +kernel))
private theorem p35027 : Nat.Prime 35027 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (211, 1)]) (.cons p2 (.cons p83 (.cons p211 .nil))) (by decide +kernel)
private theorem p1118902489 : Nat.Prime 1118902489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 3), (35027, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p35027 .nil)))) (by decide +kernel)
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p112543 : Nat.Prime 112543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18757, 1)]) (.cons p2 (.cons p3 (.cons p18757 .nil))) (by decide +kernel)
private theorem p1118902507 : Nat.Prime 1118902507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1657, 1), (112543, 1)]) (.cons p2 (.cons p3 (.cons p1657 (.cons p112543 .nil)))) (by decide +kernel)
private theorem row8361 : Covered 8361 8362 :=
  one (certified_pair (j:=8361) (d:=9) p1118902489 p1118902507 (by decide +kernel))
private theorem p32303 : Nat.Prime 32303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p31 (.cons p521 .nil))) (by decide +kernel)
private theorem p1119169739 : Nat.Prime 1119169739 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1019, 1), (32303, 1)]) (.cons p2 (.cons p17 (.cons p1019 (.cons p32303 .nil)))) (by decide +kernel)
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p47119 : Nat.Prime 47119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7853, 1)]) (.cons p2 (.cons p3 (.cons p7853 .nil))) (by decide +kernel)
private theorem p1119170489 : Nat.Prime 1119170489 :=
  certified_prime (a:=3) (f:=[(2, 3), (2969, 1), (47119, 1)]) (.cons p2 (.cons p2969 (.cons p47119 .nil))) (by decide +kernel)
private theorem row8362 : Covered 8362 8363 :=
  one (certified_pair (j:=8362) (d:=375) p1119169739 p1119170489 (by decide +kernel))
private theorem p22388753 : Nat.Prime 22388753 :=
  certified_prime (a:=5) (f:=[(2, 4), (23, 1), (83, 1), (733, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p733 .nil)))) (by decide +kernel)
private theorem p1119437651 : Nat.Prime 1119437651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (22388753, 1)]) (.cons p2 (.cons p5 (.cons p22388753 .nil))) (by decide +kernel)
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1119437873 : Nat.Prime 1119437873 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (661, 1), (15121, 1)]) (.cons p2 (.cons p7 (.cons p661 (.cons p15121 .nil)))) (by decide +kernel)
private theorem row8363 : Covered 8363 8364 :=
  one (certified_pair (j:=8363) (d:=111) p1119437651 p1119437873 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p72727 : Nat.Prime 72727 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p1119704893 : Nat.Prime 1119704893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1283, 1), (72727, 1)]) (.cons p2 (.cons p3 (.cons p1283 (.cons p72727 .nil)))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p1119705991 : Nat.Prime 1119705991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (367, 1), (7823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p367 (.cons p7823 .nil)))))) (by decide +kernel)
private theorem row8364 : Covered 8364 8365 :=
  one (certified_pair (j:=8364) (d:=549) p1119704893 p1119705991 (by decide +kernel))
private theorem p6086809 : Nat.Prime 6086809 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 1), (13, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p929 .nil))))) (by decide +kernel)
private theorem p1119972857 : Nat.Prime 1119972857 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (6086809, 1)]) (.cons p2 (.cons p23 (.cons p6086809 .nil))) (by decide +kernel)
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1119973451 : Nat.Prime 1119973451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1973, 1), (11353, 1)]) (.cons p2 (.cons p5 (.cons p1973 (.cons p11353 .nil)))) (by decide +kernel)
private theorem row8365 : Covered 8365 8366 :=
  one (certified_pair (j:=8365) (d:=297) p1119972857 p1119973451 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1854703 : Nat.Prime 1854703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (167, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p617 .nil)))) (by decide +kernel)
private theorem p1120240613 : Nat.Prime 1120240613 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (1854703, 1)]) (.cons p2 (.cons p151 (.cons p1854703 .nil))) (by decide +kernel)
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p3294827 : Nat.Prime 3294827 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (23203, 1)]) (.cons p2 (.cons p71 (.cons p23203 .nil))) (by decide +kernel)
private theorem p560120591 : Nat.Prime 560120591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (3294827, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p3294827 .nil)))) (by decide +kernel)
private theorem p1120241183 : Nat.Prime 1120241183 :=
  certified_prime (a:=5) (f:=[(2, 1), (560120591, 1)]) (.cons p2 (.cons p560120591 .nil)) (by decide +kernel)
private theorem row8366 : Covered 8366 8367 :=
  one (certified_pair (j:=8366) (d:=285) p1120240613 p1120241183 (by decide +kernel))
private theorem p1120508461 : Nat.Prime 1120508461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (1153, 1), (5399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 (.cons p5399 .nil))))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p137519 : Nat.Prime 137519 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (2371, 1)]) (.cons p2 (.cons p29 (.cons p2371 .nil))) (by decide +kernel)
private theorem p275039 : Nat.Prime 275039 :=
  certified_prime (a:=7) (f:=[(2, 1), (137519, 1)]) (.cons p2 (.cons p137519 .nil)) (by decide +kernel)
private theorem p1120508887 : Nat.Prime 1120508887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (275039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p275039 .nil))))) (by decide +kernel)
private theorem row8367 : Covered 8367 8368 :=
  one (certified_pair (j:=8367) (d:=213) p1120508461 p1120508887 (by decide +kernel))
private theorem p1120776413 : Nat.Prime 1120776413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (97, 1), (167, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p167 (.cons p353 .nil))))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p34327 : Nat.Prime 34327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p1120776551 : Nat.Prime 1120776551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (653, 1), (34327, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p34327 .nil)))) (by decide +kernel)
private theorem row8368 : Covered 8368 8369 :=
  one (certified_pair (j:=8368) (d:=69) p1120776413 p1120776551 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p1121044157 : Nat.Prime 1121044157 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2713, 1), (5437, 1)]) (.cons p2 (.cons p19 (.cons p2713 (.cons p5437 .nil)))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p220939 : Nat.Prime 220939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p1121044487 : Nat.Prime 1121044487 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (59, 1), (220939, 1)]) (.cons p2 (.cons p43 (.cons p59 (.cons p220939 .nil)))) (by decide +kernel)
private theorem row8369 : Covered 8369 8370 :=
  one (certified_pair (j:=8369) (d:=165) p1121044157 p1121044487 (by decide +kernel))
private theorem p1121311861 : Nat.Prime 1121311861 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (43, 1), (613, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p613 (.cons p709 .nil)))))) (by decide +kernel)
private theorem p29033 : Nat.Prime 29033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (191, 1)]) (.cons p2 (.cons p19 (.cons p191 .nil))) (by decide +kernel)
private theorem p1121312527 : Nat.Prime 1121312527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (157, 1), (29033, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p157 (.cons p29033 .nil))))) (by decide +kernel)
private theorem row8370 : Covered 8370 8371 :=
  one (certified_pair (j:=8370) (d:=333) p1121311861 p1121312527 (by decide +kernel))
private theorem p31247 : Nat.Prime 31247 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (919, 1)]) (.cons p2 (.cons p17 (.cons p919 .nil))) (by decide +kernel)
private theorem p1121579819 : Nat.Prime 1121579819 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (137, 1), (31247, 1)]) (.cons p2 (.cons p131 (.cons p137 (.cons p31247 .nil)))) (by decide +kernel)
private theorem p1001411 : Nat.Prime 1001411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (239, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p419 .nil)))) (by decide +kernel)
private theorem p20028221 : Nat.Prime 20028221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (1001411, 1)]) (.cons p2 (.cons p5 (.cons p1001411 .nil))) (by decide +kernel)
private theorem p1121580377 : Nat.Prime 1121580377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (20028221, 1)]) (.cons p2 (.cons p7 (.cons p20028221 .nil))) (by decide +kernel)
private theorem row8371 : Covered 8371 8372 :=
  one (certified_pair (j:=8371) (d:=279) p1121579819 p1121580377 (by decide +kernel))
private theorem p1121847911 : Nat.Prime 1121847911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (173, 1), (617, 1), (1051, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p617 (.cons p1051 .nil))))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p1121848157 : Nat.Prime 1121848157 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (17, 1), (43, 1), (2683, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p43 (.cons p2683 .nil)))))) (by decide +kernel)
private theorem row8372 : Covered 8372 8373 :=
  one (certified_pair (j:=8372) (d:=123) p1121847911 p1121848157 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p18743 : Nat.Prime 18743 :=
  certified_prime (a:=5) (f:=[(2, 1), (9371, 1)]) (.cons p2 (.cons p9371 .nil)) (by decide +kernel)
private theorem p112459 : Nat.Prime 112459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (18743, 1)]) (.cons p2 (.cons p3 (.cons p18743 .nil))) (by decide +kernel)
private theorem p1122115903 : Nat.Prime 1122115903 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1663, 1), (112459, 1)]) (.cons p2 (.cons p3 (.cons p1663 (.cons p112459 .nil)))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p26717 : Nat.Prime 26717 :=
  certified_prime (a:=2) (f:=[(2, 2), (6679, 1)]) (.cons p2 (.cons p6679 .nil)) (by decide +kernel)
private theorem p534341 : Nat.Prime 534341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (26717, 1)]) (.cons p2 (.cons p5 (.cons p26717 .nil))) (by decide +kernel)
private theorem p1122116101 : Nat.Prime 1122116101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (534341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p534341 .nil))))) (by decide +kernel)
private theorem row8373 : Covered 8373 8374 :=
  one (certified_pair (j:=8373) (d:=99) p1122115903 p1122116101 (by decide +kernel))
private theorem p23669 : Nat.Prime 23669 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (97, 1)]) (.cons p2 (.cons p61 (.cons p97 .nil))) (by decide +kernel)
private theorem p1122383981 : Nat.Prime 1122383981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2371, 1), (23669, 1)]) (.cons p2 (.cons p5 (.cons p2371 (.cons p23669 .nil)))) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p221203 : Nat.Prime 221203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (12289, 1)]) (.cons p2 (.cons p3 (.cons p12289 .nil))) (by decide +kernel)
private theorem p1122384023 : Nat.Prime 1122384023 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (59, 1), (221203, 1)]) (.cons p2 (.cons p43 (.cons p59 (.cons p221203 .nil)))) (by decide +kernel)
private theorem row8374 : Covered 8374 8375 :=
  one (certified_pair (j:=8374) (d:=21) p1122383981 p1122384023 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p361679 : Nat.Prime 361679 :=
  certified_prime (a:=13) (f:=[(2, 1), (139, 1), (1301, 1)]) (.cons p2 (.cons p139 (.cons p1301 .nil))) (by decide +kernel)
private theorem p1122651617 : Nat.Prime 1122651617 :=
  certified_prime (a:=3) (f:=[(2, 5), (97, 1), (361679, 1)]) (.cons p2 (.cons p97 (.cons p361679 .nil))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1122652451 : Nat.Prime 1122652451 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (3673, 1), (6113, 1)]) (.cons p2 (.cons p5 (.cons p3673 (.cons p6113 .nil)))) (by decide +kernel)
private theorem row8375 : Covered 8375 8376 :=
  one (certified_pair (j:=8375) (d:=417) p1122651617 p1122652451 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p3342023 : Nat.Prime 3342023 :=
  certified_prime (a:=5) (f:=[(2, 1), (379, 1), (4409, 1)]) (.cons p2 (.cons p379 (.cons p4409 .nil))) (by decide +kernel)
private theorem p46788323 : Nat.Prime 46788323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3342023, 1)]) (.cons p2 (.cons p7 (.cons p3342023 .nil))) (by decide +kernel)
private theorem p1122919753 : Nat.Prime 1122919753 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (46788323, 1)]) (.cons p2 (.cons p3 (.cons p46788323 .nil))) (by decide +kernel)
private theorem p2970689 : Nat.Prime 2970689 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (19, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p349 .nil)))) (by decide +kernel)
private theorem p1122920443 : Nat.Prime 1122920443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (2970689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2970689 .nil)))) (by decide +kernel)
private theorem row8376 : Covered 8376 8377 :=
  one (certified_pair (j:=8376) (d:=345) p1122919753 p1122920443 (by decide +kernel))
private theorem p11027 : Nat.Prime 11027 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (149, 1)]) (.cons p2 (.cons p37 (.cons p149 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p50929 : Nat.Prime 50929 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p1123188167 : Nat.Prime 1123188167 :=
  certified_prime (a:=5) (f:=[(2, 1), (11027, 1), (50929, 1)]) (.cons p2 (.cons p11027 (.cons p50929 .nil))) (by decide +kernel)
private theorem p1123188221 : Nat.Prime 1123188221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (73, 1), (97, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p73 (.cons p97 (.cons p103 .nil))))))) (by decide +kernel)
private theorem row8377 : Covered 8377 8378 :=
  one (certified_pair (j:=8377) (d:=27) p1123188167 p1123188221 (by decide +kernel))
private theorem p16111 : Nat.Prime 16111 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p289999 : Nat.Prime 289999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (16111, 1)]) (.cons p2 (.cons p3 (.cons p16111 .nil))) (by decide +kernel)
private theorem p1123456127 : Nat.Prime 1123456127 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (149, 1), (289999, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p289999 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1123456517 : Nat.Prime 1123456517 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (13, 1), (271, 1), (1627, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p271 (.cons p1627 .nil))))) (by decide +kernel)
private theorem row8378 : Covered 8378 8379 :=
  one (certified_pair (j:=8378) (d:=195) p1123456127 p1123456517 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p187287391 : Nat.Prime 187287391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (5, 1), (23, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p1123724347 : Nat.Prime 1123724347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (187287391, 1)]) (.cons p2 (.cons p3 (.cons p187287391 .nil))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p17107 : Nat.Prime 17107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p1123724617 : Nat.Prime 1123724617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (23, 1), (17107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p17107 .nil)))))) (by decide +kernel)
private theorem row8379 : Covered 8379 8380 :=
  one (certified_pair (j:=8379) (d:=135) p1123724347 p1123724617 (by decide +kernel))
private theorem p1123992629 : Nat.Prime 1123992629 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (107, 1), (193, 1), (1237, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p193 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p128987 : Nat.Prime 128987 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (13, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1123992719 : Nat.Prime 1123992719 :=
  certified_prime (a:=11) (f:=[(2, 1), (4357, 1), (128987, 1)]) (.cons p2 (.cons p4357 (.cons p128987 .nil))) (by decide +kernel)
private theorem row8380 : Covered 8380 8381 :=
  one (certified_pair (j:=8380) (d:=45) p1123992629 p1123992719 (by decide +kernel))
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p562130351 : Nat.Prime 562130351 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 2), (23, 1), (167, 1), (2927, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p167 (.cons p2927 .nil))))) (by decide +kernel)
private theorem p1124260703 : Nat.Prime 1124260703 :=
  certified_prime (a:=5) (f:=[(2, 1), (562130351, 1)]) (.cons p2 (.cons p562130351 .nil)) (by decide +kernel)
private theorem p325307 : Nat.Prime 325307 :=
  certified_prime (a:=2) (f:=[(2, 1), (311, 1), (523, 1)]) (.cons p2 (.cons p311 (.cons p523 .nil))) (by decide +kernel)
private theorem p11711053 : Nat.Prime 11711053 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (325307, 1)]) (.cons p2 (.cons p3 (.cons p325307 .nil))) (by decide +kernel)
private theorem p281065273 : Nat.Prime 281065273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11711053, 1)]) (.cons p2 (.cons p3 (.cons p11711053 .nil))) (by decide +kernel)
private theorem p1124261093 : Nat.Prime 1124261093 :=
  certified_prime (a:=2) (f:=[(2, 2), (281065273, 1)]) (.cons p2 (.cons p281065273 .nil)) (by decide +kernel)
private theorem row8381 : Covered 8381 8382 :=
  one (certified_pair (j:=8381) (d:=195) p1124260703 p1124261093 (by decide +kernel))
private theorem p146423 : Nat.Prime 146423 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (409, 1)]) (.cons p2 (.cons p179 (.cons p409 .nil))) (by decide +kernel)
private theorem p1124528641 : Nat.Prime 1124528641 :=
  certified_prime (a:=14) (f:=[(2, 9), (3, 1), (5, 1), (146423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p146423 .nil)))) (by decide +kernel)
private theorem p203057 : Nat.Prime 203057 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 3), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p1124529667 : Nat.Prime 1124529667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (71, 1), (203057, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p203057 .nil))))) (by decide +kernel)
private theorem row8382 : Covered 8382 8383 :=
  one (certified_pair (j:=8382) (d:=513) p1124528641 p1124529667 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p68087 : Nat.Prime 68087 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (577, 1)]) (.cons p2 (.cons p59 (.cons p577 .nil))) (by decide +kernel)
private theorem p1124797241 : Nat.Prime 1124797241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (59, 1), (68087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p68087 .nil))))) (by decide +kernel)
private theorem p562398821 : Nat.Prime 562398821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2053, 1), (13697, 1)]) (.cons p2 (.cons p5 (.cons p2053 (.cons p13697 .nil)))) (by decide +kernel)
private theorem p1124797643 : Nat.Prime 1124797643 :=
  certified_prime (a:=2) (f:=[(2, 1), (562398821, 1)]) (.cons p2 (.cons p562398821 .nil)) (by decide +kernel)
private theorem row8383 : Covered 8383 8384 :=
  one (certified_pair (j:=8383) (d:=201) p1124797241 p1124797643 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p471923 : Nat.Prime 471923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (1129, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p1125064433 : Nat.Prime 1125064433 :=
  certified_prime (a:=3) (f:=[(2, 4), (149, 1), (471923, 1)]) (.cons p2 (.cons p149 (.cons p471923 .nil))) (by decide +kernel)
private theorem p243521 : Nat.Prime 243521 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p761 .nil))) (by decide +kernel)
private theorem p16072387 : Nat.Prime 16072387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (243521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p243521 .nil)))) (by decide +kernel)
private theorem p1125067091 : Nat.Prime 1125067091 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (16072387, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16072387 .nil)))) (by decide +kernel)
private theorem row8384 : Covered 8384 8385 :=
  one (certified_pair (j:=8384) (d:=1329) p1125064433 p1125067091 (by decide +kernel))
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p60037 : Nat.Prime 60037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5003, 1)]) (.cons p2 (.cons p3 (.cons p5003 .nil))) (by decide +kernel)
private theorem p1125333529 : Nat.Prime 1125333529 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (71, 1), (60037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p60037 .nil))))) (by decide +kernel)
private theorem p9871357 : Nat.Prime 9871357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (53, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p53 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p1125334699 : Nat.Prime 1125334699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (9871357, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9871357 .nil)))) (by decide +kernel)
private theorem row8385 : Covered 8385 8386 :=
  one (certified_pair (j:=8385) (d:=585) p1125333529 p1125334699 (by decide +kernel))
private theorem p1125602369 : Nat.Prime 1125602369 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (17, 1), (163, 1), (577, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p163 (.cons p577 .nil))))) (by decide +kernel)
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p99277 : Nat.Prime 99277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8273, 1)]) (.cons p2 (.cons p3 (.cons p8273 .nil))) (by decide +kernel)
private theorem p1125602627 : Nat.Prime 1125602627 :=
  certified_prime (a:=2) (f:=[(2, 1), (5669, 1), (99277, 1)]) (.cons p2 (.cons p5669 (.cons p99277 .nil))) (by decide +kernel)
private theorem row8386 : Covered 8386 8387 :=
  one (certified_pair (j:=8386) (d:=129) p1125602369 p1125602627 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p6325117 : Nat.Prime 6325117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (31, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p347 .nil))))) (by decide +kernel)
private theorem p1125870827 : Nat.Prime 1125870827 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (6325117, 1)]) (.cons p2 (.cons p89 (.cons p6325117 .nil))) (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p37529 : Nat.Prime 37529 :=
  certified_prime (a:=3) (f:=[(2, 3), (4691, 1)]) (.cons p2 (.cons p4691 .nil)) (by decide +kernel)
private theorem p1125871 : Nat.Prime 1125871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37529 .nil)))) (by decide +kernel)
private theorem p1125871001 : Nat.Prime 1125871001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (1125871, 1)]) (.cons p2 (.cons p5 (.cons p1125871 .nil))) (by decide +kernel)
private theorem row8387 : Covered 8387 8388 :=
  one (certified_pair (j:=8387) (d:=87) p1125870827 p1125871001 (by decide +kernel))
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1126139221 : Nat.Prime 1126139221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (373, 1), (5591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 (.cons p5591 .nil))))) (by decide +kernel)
private theorem p261043 : Nat.Prime 261043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (139, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p313 .nil)))) (by decide +kernel)
private theorem p1126139503 : Nat.Prime 1126139503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (719, 1), (261043, 1)]) (.cons p2 (.cons p3 (.cons p719 (.cons p261043 .nil)))) (by decide +kernel)
private theorem row8388 : Covered 8388 8389 :=
  one (certified_pair (j:=8388) (d:=141) p1126139221 p1126139503 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1126407521 : Nat.Prime 1126407521 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (23, 1), (73, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p73 (.cons p599 .nil)))))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p24533 : Nat.Prime 24533 :=
  certified_prime (a:=2) (f:=[(2, 2), (6133, 1)]) (.cons p2 (.cons p6133 .nil)) (by decide +kernel)
private theorem p1126408163 : Nat.Prime 1126408163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2087, 1), (24533, 1)]) (.cons p2 (.cons p11 (.cons p2087 (.cons p24533 .nil)))) (by decide +kernel)
private theorem row8389 : Covered 8389 8390 :=
  one (certified_pair (j:=8389) (d:=321) p1126407521 p1126408163 (by decide +kernel))
private theorem p141649 : Nat.Prime 141649 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1126676147 : Nat.Prime 1126676147 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (97, 1), (141649, 1)]) (.cons p2 (.cons p41 (.cons p97 (.cons p141649 .nil)))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14083457 : Nat.Prime 14083457 :=
  certified_prime (a:=3) (f:=[(2, 7), (47, 1), (2341, 1)]) (.cons p2 (.cons p47 (.cons p2341 .nil))) (by decide +kernel)
private theorem p1126676561 : Nat.Prime 1126676561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (14083457, 1)]) (.cons p2 (.cons p5 (.cons p14083457 .nil))) (by decide +kernel)
private theorem row8390 : Covered 8390 8391 :=
  one (certified_pair (j:=8390) (d:=207) p1126676147 p1126676561 (by decide +kernel))
private theorem p849883 : Nat.Prime 849883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (79, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p163 .nil))))) (by decide +kernel)
private theorem p1126944859 : Nat.Prime 1126944859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (849883, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p849883 .nil))))) (by decide +kernel)
private theorem p22717 : Nat.Prime 22717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p1126944937 : Nat.Prime 1126944937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (53, 1), (22717, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p22717 .nil))))) (by decide +kernel)
private theorem row8391 : Covered 8391 8392 :=
  one (certified_pair (j:=8391) (d:=39) p1126944859 p1126944937 (by decide +kernel))
private theorem p337489 : Nat.Prime 337489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (79, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1127213261 : Nat.Prime 1127213261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (167, 1), (337489, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p337489 .nil)))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p14831759 : Nat.Prime 14831759 :=
  certified_prime (a:=13) (f:=[(2, 1), (71, 1), (149, 1), (701, 1)]) (.cons p2 (.cons p71 (.cons p149 (.cons p701 .nil)))) (by decide +kernel)
private theorem p563606843 : Nat.Prime 563606843 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (14831759, 1)]) (.cons p2 (.cons p19 (.cons p14831759 .nil))) (by decide +kernel)
private theorem p1127213687 : Nat.Prime 1127213687 :=
  certified_prime (a:=5) (f:=[(2, 1), (563606843, 1)]) (.cons p2 (.cons p563606843 .nil)) (by decide +kernel)
private theorem row8392 : Covered 8392 8393 :=
  one (certified_pair (j:=8392) (d:=213) p1127213261 p1127213687 (by decide +kernel))
private theorem p578789 : Nat.Prime 578789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (2953, 1)]) (.cons p2 (.cons p7 (.cons p2953 .nil))) (by decide +kernel)
private theorem p1157579 : Nat.Prime 1157579 :=
  certified_prime (a:=2) (f:=[(2, 1), (578789, 1)]) (.cons p2 (.cons p578789 .nil)) (by decide +kernel)
private theorem p1127481947 : Nat.Prime 1127481947 :=
  certified_prime (a:=2) (f:=[(2, 1), (487, 1), (1157579, 1)]) (.cons p2 (.cons p487 (.cons p1157579 .nil))) (by decide +kernel)
private theorem p207563 : Nat.Prime 207563 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (1759, 1)]) (.cons p2 (.cons p59 (.cons p1759 .nil))) (by decide +kernel)
private theorem p1127482217 : Nat.Prime 1127482217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (97, 1), (207563, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p207563 .nil)))) (by decide +kernel)
private theorem row8393 : Covered 8393 8394 :=
  one (certified_pair (j:=8393) (d:=135) p1127481947 p1127482217 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p1127750683 : Nat.Prime 1127750683 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1), (983, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p983 (.cons p1787 .nil))))) (by decide +kernel)
private theorem p184273 : Nat.Prime 184273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p349 .nil)))) (by decide +kernel)
private theorem p1127750761 : Nat.Prime 1127750761 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (184273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p184273 .nil))))) (by decide +kernel)
private theorem row8394 : Covered 8394 8395 :=
  one (certified_pair (j:=8394) (d:=39) p1127750683 p1127750761 (by decide +kernel))
private theorem p5419 : Nat.Prime 5419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p14100239 : Nat.Prime 14100239 :=
  certified_prime (a:=17) (f:=[(2, 1), (1301, 1), (5419, 1)]) (.cons p2 (.cons p1301 (.cons p5419 .nil))) (by decide +kernel)
private theorem p1128019121 : Nat.Prime 1128019121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (14100239, 1)]) (.cons p2 (.cons p5 (.cons p14100239 .nil))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p896677 : Nat.Prime 896677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6793 .nil)))) (by decide +kernel)
private theorem p1128019667 : Nat.Prime 1128019667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (896677, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p896677 .nil)))) (by decide +kernel)
private theorem row8395 : Covered 8395 8396 :=
  one (certified_pair (j:=8395) (d:=273) p1128019121 p1128019667 (by decide +kernel))
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p1128288017 : Nat.Prime 1128288017 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (1009, 1), (1487, 1)]) (.cons p2 (.cons p47 (.cons p1009 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p1308919 : Nat.Prime 1308919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (97, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p173 .nil))))) (by decide +kernel)
private theorem p1128288179 : Nat.Prime 1128288179 :=
  certified_prime (a:=2) (f:=[(2, 1), (431, 1), (1308919, 1)]) (.cons p2 (.cons p431 (.cons p1308919 .nil))) (by decide +kernel)
private theorem row8396 : Covered 8396 8397 :=
  one (certified_pair (j:=8396) (d:=81) p1128288017 p1128288179 (by decide +kernel))
private theorem p4179839 : Nat.Prime 4179839 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (373, 1), (431, 1)]) (.cons p2 (.cons p13 (.cons p373 (.cons p431 .nil)))) (by decide +kernel)
private theorem p1128556531 : Nat.Prime 1128556531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (4179839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4179839 .nil)))) (by decide +kernel)
private theorem p176779 : Nat.Prime 176779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1128557137 : Nat.Prime 1128557137 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (176779, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p176779 .nil))))) (by decide +kernel)
private theorem row8397 : Covered 8397 8398 :=
  one (certified_pair (j:=8397) (d:=303) p1128556531 p1128557137 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p10979 : Nat.Prime 10979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (499, 1)]) (.cons p2 (.cons p11 (.cons p499 .nil))) (by decide +kernel)
private theorem p131749 : Nat.Prime 131749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10979, 1)]) (.cons p2 (.cons p3 (.cons p10979 .nil))) (by decide +kernel)
private theorem p282206359 : Nat.Prime 282206359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (131749, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p131749 .nil))))) (by decide +kernel)
private theorem p1128825437 : Nat.Prime 1128825437 :=
  certified_prime (a:=2) (f:=[(2, 2), (282206359, 1)]) (.cons p2 (.cons p282206359 .nil)) (by decide +kernel)
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1128825767 : Nat.Prime 1128825767 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (1907, 1), (6883, 1)]) (.cons p2 (.cons p43 (.cons p1907 (.cons p6883 .nil)))) (by decide +kernel)
private theorem row8398 : Covered 8398 8399 :=
  one (certified_pair (j:=8398) (d:=165) p1128825437 p1128825767 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p20963 : Nat.Prime 20963 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (223, 1)]) (.cons p2 (.cons p47 (.cons p223 .nil))) (by decide +kernel)
private theorem p41927 : Nat.Prime 41927 :=
  certified_prime (a:=5) (f:=[(2, 1), (20963, 1)]) (.cons p2 (.cons p20963 .nil)) (by decide +kernel)
private theorem p1129094111 : Nat.Prime 1129094111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2693, 1), (41927, 1)]) (.cons p2 (.cons p5 (.cons p2693 (.cons p41927 .nil)))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p25661243 : Nat.Prime 25661243 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (151, 1), (2741, 1)]) (.cons p2 (.cons p31 (.cons p151 (.cons p2741 .nil)))) (by decide +kernel)
private theorem p1129094693 : Nat.Prime 1129094693 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (25661243, 1)]) (.cons p2 (.cons p11 (.cons p25661243 .nil))) (by decide +kernel)
private theorem row8399 : Covered 8399 8400 :=
  one (certified_pair (j:=8399) (d:=291) p1129094111 p1129094693 (by decide +kernel))
private theorem p8609 : Nat.Prime 8609 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p94113589 : Nat.Prime 94113589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (911, 1), (8609, 1)]) (.cons p2 (.cons p3 (.cons p911 (.cons p8609 .nil)))) (by decide +kernel)
private theorem p1129363069 : Nat.Prime 1129363069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (94113589, 1)]) (.cons p2 (.cons p3 (.cons p94113589 .nil))) (by decide +kernel)
private theorem p2323793 : Nat.Prime 2323793 :=
  certified_prime (a:=3) (f:=[(2, 4), (311, 1), (467, 1)]) (.cons p2 (.cons p311 (.cons p467 .nil))) (by decide +kernel)
private theorem p1129363399 : Nat.Prime 1129363399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (2323793, 1)]) (.cons p2 (.cons p3 (.cons p2323793 .nil))) (by decide +kernel)
private theorem row8400 : Covered 8400 8401 :=
  one (certified_pair (j:=8400) (d:=165) p1129363069 p1129363399 (by decide +kernel))
private theorem p13007 : Nat.Prime 13007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p929 .nil))) (by decide +kernel)
private theorem p35300999 : Nat.Prime 35300999 :=
  certified_prime (a:=13) (f:=[(2, 1), (23, 1), (59, 1), (13007, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p13007 .nil)))) (by decide +kernel)
private theorem p1129631969 : Nat.Prime 1129631969 :=
  certified_prime (a:=3) (f:=[(2, 5), (35300999, 1)]) (.cons p2 (.cons p35300999 .nil)) (by decide +kernel)
private theorem p5043001 : Nat.Prime 5043001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (41, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p564816113 : Nat.Prime 564816113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (5043001, 1)]) (.cons p2 (.cons p7 (.cons p5043001 .nil))) (by decide +kernel)
private theorem p1129632227 : Nat.Prime 1129632227 :=
  certified_prime (a:=2) (f:=[(2, 1), (564816113, 1)]) (.cons p2 (.cons p564816113 .nil)) (by decide +kernel)
private theorem row8401 : Covered 8401 8402 :=
  one (certified_pair (j:=8401) (d:=129) p1129631969 p1129632227 (by decide +kernel))
private theorem p2664859 : Nat.Prime 2664859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p947 .nil))))) (by decide +kernel)
private theorem p1129900217 : Nat.Prime 1129900217 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (2664859, 1)]) (.cons p2 (.cons p53 (.cons p2664859 .nil))) (by decide +kernel)
private theorem p229189 : Nat.Prime 229189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p269 .nil)))) (by decide +kernel)
private theorem p1129901771 : Nat.Prime 1129901771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (29, 1), (229189, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p229189 .nil))))) (by decide +kernel)
private theorem row8402 : Covered 8402 8403 :=
  one (certified_pair (j:=8402) (d:=777) p1129900217 p1129901771 (by decide +kernel))
private theorem p157889 : Nat.Prime 157889 :=
  certified_prime (a:=3) (f:=[(2, 6), (2467, 1)]) (.cons p2 (.cons p2467 .nil)) (by decide +kernel)
private theorem p1130169463 : Nat.Prime 1130169463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1), (157889, 1)]) (.cons p2 (.cons p3 (.cons p1193 (.cons p157889 .nil)))) (by decide +kernel)
private theorem p1130170381 : Nat.Prime 1130170381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (401, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p401 (.cons p439 .nil)))))) (by decide +kernel)
private theorem row8403 : Covered 8403 8404 :=
  one (certified_pair (j:=8403) (d:=459) p1130169463 p1130170381 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p18232883 : Nat.Prime 18232883 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1), (3121, 1)]) (.cons p2 (.cons p23 (.cons p127 (.cons p3121 .nil)))) (by decide +kernel)
private theorem p1130438747 : Nat.Prime 1130438747 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (18232883, 1)]) (.cons p2 (.cons p31 (.cons p18232883 .nil))) (by decide +kernel)
private theorem p120157 : Nat.Prime 120157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p720943 : Nat.Prime 720943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (120157, 1)]) (.cons p2 (.cons p3 (.cons p120157 .nil))) (by decide +kernel)
private theorem p2883773 : Nat.Prime 2883773 :=
  certified_prime (a:=2) (f:=[(2, 2), (720943, 1)]) (.cons p2 (.cons p720943 .nil)) (by decide +kernel)
private theorem p1130439017 : Nat.Prime 1130439017 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (2883773, 1)]) (.cons p2 (.cons p7 (.cons p2883773 .nil))) (by decide +kernel)
private theorem row8404 : Covered 8404 8405 :=
  one (certified_pair (j:=8404) (d:=135) p1130438747 p1130439017 (by decide +kernel))
private theorem p2523901 : Nat.Prime 2523901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (47, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p179 .nil))))) (by decide +kernel)
private theorem p1130707649 : Nat.Prime 1130707649 :=
  certified_prime (a:=6) (f:=[(2, 6), (7, 1), (2523901, 1)]) (.cons p2 (.cons p7 (.cons p2523901 .nil))) (by decide +kernel)
private theorem p10872193 : Nat.Prime 10872193 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (23, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p43488773 : Nat.Prime 43488773 :=
  certified_prime (a:=2) (f:=[(2, 2), (10872193, 1)]) (.cons p2 (.cons p10872193 .nil)) (by decide +kernel)
private theorem p1130708099 : Nat.Prime 1130708099 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (43488773, 1)]) (.cons p2 (.cons p13 (.cons p43488773 .nil))) (by decide +kernel)
private theorem row8405 : Covered 8405 8406 :=
  one (certified_pair (j:=8405) (d:=225) p1130707649 p1130708099 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p188496107 : Nat.Prime 188496107 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (631, 1), (3643, 1)]) (.cons p2 (.cons p41 (.cons p631 (.cons p3643 .nil)))) (by decide +kernel)
private theorem p1130976643 : Nat.Prime 1130976643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (188496107, 1)]) (.cons p2 (.cons p3 (.cons p188496107 .nil))) (by decide +kernel)
private theorem p14653 : Nat.Prime 14653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1130977153 : Nat.Prime 1130977153 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (67, 1), (14653, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p14653 .nil)))) (by decide +kernel)
private theorem row8406 : Covered 8406 8407 :=
  one (certified_pair (j:=8406) (d:=255) p1130976643 p1130977153 (by decide +kernel))
private theorem p10973 : Nat.Prime 10973 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p211 .nil))) (by decide +kernel)
private theorem p65839 : Nat.Prime 65839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10973, 1)]) (.cons p2 (.cons p3 (.cons p10973 .nil))) (by decide +kernel)
private theorem p1131245699 : Nat.Prime 1131245699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (71, 1), (65839, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p65839 .nil)))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p8837861 : Nat.Prime 8837861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (163, 1), (2711, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p2711 .nil)))) (by decide +kernel)
private theorem p1131246209 : Nat.Prime 1131246209 :=
  certified_prime (a:=3) (f:=[(2, 7), (8837861, 1)]) (.cons p2 (.cons p8837861 .nil)) (by decide +kernel)
private theorem row8407 : Covered 8407 8408 :=
  one (certified_pair (j:=8407) (d:=255) p1131245699 p1131246209 (by decide +kernel))
private theorem p1131514073 : Nat.Prime 1131514073 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 2), (131, 1), (157, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p131 (.cons p157 .nil))))) (by decide +kernel)
private theorem p116531 : Nat.Prime 116531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p271 .nil)))) (by decide +kernel)
private theorem p1131516011 : Nat.Prime 1131516011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (971, 1), (116531, 1)]) (.cons p2 (.cons p5 (.cons p971 (.cons p116531 .nil)))) (by decide +kernel)
private theorem row8408 : Covered 8408 8409 :=
  one (certified_pair (j:=8408) (d:=969) p1131514073 p1131516011 (by decide +kernel))
private theorem p898241 : Nat.Prime 898241 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p1131783661 : Nat.Prime 1131783661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (898241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p898241 .nil))))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p114599 : Nat.Prime 114599 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (5209, 1)]) (.cons p2 (.cons p11 (.cons p5209 .nil))) (by decide +kernel)
private theorem p229199 : Nat.Prime 229199 :=
  certified_prime (a:=11) (f:=[(2, 1), (114599, 1)]) (.cons p2 (.cons p114599 .nil)) (by decide +kernel)
private theorem p1131784663 : Nat.Prime 1131784663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (823, 1), (229199, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p229199 .nil)))) (by decide +kernel)
private theorem row8409 : Covered 8409 8410 :=
  one (certified_pair (j:=8409) (d:=501) p1131783661 p1131784663 (by decide +kernel))
private theorem p1040489 : Nat.Prime 1040489 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (1567, 1)]) (.cons p2 (.cons p83 (.cons p1567 .nil))) (by decide +kernel)
private theorem p2080979 : Nat.Prime 2080979 :=
  certified_prime (a:=2) (f:=[(2, 1), (1040489, 1)]) (.cons p2 (.cons p1040489 .nil)) (by decide +kernel)
private theorem p4161959 : Nat.Prime 4161959 :=
  certified_prime (a:=7) (f:=[(2, 1), (2080979, 1)]) (.cons p2 (.cons p2080979 .nil)) (by decide +kernel)
private theorem p1132052849 : Nat.Prime 1132052849 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (4161959, 1)]) (.cons p2 (.cons p17 (.cons p4161959 .nil))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p1132053779 : Nat.Prime 1132053779 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (1787, 1), (4339, 1)]) (.cons p2 (.cons p73 (.cons p1787 (.cons p4339 .nil)))) (by decide +kernel)
private theorem row8410 : Covered 8410 8411 :=
  one (certified_pair (j:=8410) (d:=465) p1132052849 p1132053779 (by decide +kernel))
private theorem p1132322339 : Nat.Prime 1132322339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (41, 1), (199, 1), (431, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p41 (.cons p199 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p17692541 : Nat.Prime 17692541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (229, 1), (3863, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p3863 .nil)))) (by decide +kernel)
private theorem p35385083 : Nat.Prime 35385083 :=
  certified_prime (a:=2) (f:=[(2, 1), (17692541, 1)]) (.cons p2 (.cons p17692541 .nil)) (by decide +kernel)
private theorem p1132322657 : Nat.Prime 1132322657 :=
  certified_prime (a:=3) (f:=[(2, 5), (35385083, 1)]) (.cons p2 (.cons p35385083 .nil)) (by decide +kernel)
private theorem row8411 : Covered 8411 8412 :=
  one (certified_pair (j:=8411) (d:=159) p1132322339 p1132322657 (by decide +kernel))
private theorem p460403 : Nat.Prime 460403 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (1091, 1)]) (.cons p2 (.cons p211 (.cons p1091 .nil))) (by decide +kernel)
private theorem p1132591381 : Nat.Prime 1132591381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (460403, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p460403 .nil))))) (by decide +kernel)
private theorem p3146089 : Nat.Prime 3146089 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p701 .nil))))) (by decide +kernel)
private theorem p188765341 : Nat.Prime 188765341 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (3146089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3146089 .nil)))) (by decide +kernel)
private theorem p1132592047 : Nat.Prime 1132592047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (188765341, 1)]) (.cons p2 (.cons p3 (.cons p188765341 .nil))) (by decide +kernel)
private theorem row8412 : Covered 8412 8413 :=
  one (certified_pair (j:=8412) (d:=333) p1132591381 p1132592047 (by decide +kernel))
private theorem p9137 : Nat.Prime 9137 :=
  certified_prime (a:=3) (f:=[(2, 4), (571, 1)]) (.cons p2 (.cons p571 .nil)) (by decide +kernel)
private theorem p1132860083 : Nat.Prime 1132860083 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1319, 1), (9137, 1)]) (.cons p2 (.cons p47 (.cons p1319 (.cons p9137 .nil)))) (by decide +kernel)
private theorem p1287343 : Nat.Prime 1287343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p601 .nil))))) (by decide +kernel)
private theorem p1132861841 : Nat.Prime 1132861841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (1287343, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1287343 .nil)))) (by decide +kernel)
private theorem row8413 : Covered 8413 8414 :=
  one (certified_pair (j:=8413) (d:=879) p1132860083 p1132861841 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p44809 : Nat.Prime 44809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p1867 .nil))) (by decide +kernel)
private theorem p1133129993 : Nat.Prime 1133129993 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (109, 1), (44809, 1)]) (.cons p2 (.cons p29 (.cons p109 (.cons p44809 .nil)))) (by decide +kernel)
private theorem p9491 : Nat.Prime 9491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p11939 : Nat.Prime 11939 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p47 (.cons p127 .nil))) (by decide +kernel)
private theorem p1133130491 : Nat.Prime 1133130491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9491, 1), (11939, 1)]) (.cons p2 (.cons p5 (.cons p9491 (.cons p11939 .nil)))) (by decide +kernel)
private theorem row8414 : Covered 8414 8415 :=
  one (certified_pair (j:=8414) (d:=249) p1133129993 p1133130491 (by decide +kernel))
private theorem p1133399317 : Nat.Prime 1133399317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (547, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p547 (.cons p1451 .nil)))))) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p1133399791 : Nat.Prime 1133399791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (149, 1), (9391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p9391 .nil))))) (by decide +kernel)
private theorem row8415 : Covered 8415 8416 :=
  one (certified_pair (j:=8415) (d:=237) p1133399317 p1133399791 (by decide +kernel))
private theorem p127207 : Nat.Prime 127207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p191 .nil)))) (by decide +kernel)
private theorem p141708599 : Nat.Prime 141708599 :=
  certified_prime (a:=7) (f:=[(2, 1), (557, 1), (127207, 1)]) (.cons p2 (.cons p557 (.cons p127207 .nil))) (by decide +kernel)
private theorem p1133668793 : Nat.Prime 1133668793 :=
  certified_prime (a:=3) (f:=[(2, 3), (141708599, 1)]) (.cons p2 (.cons p141708599 .nil)) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p161999 : Nat.Prime 161999 :=
  certified_prime (a:=13) (f:=[(2, 1), (107, 1), (757, 1)]) (.cons p2 (.cons p107 (.cons p757 .nil))) (by decide +kernel)
private theorem p1133669003 : Nat.Prime 1133669003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3499, 1), (161999, 1)]) (.cons p2 (.cons p3499 (.cons p161999 .nil))) (by decide +kernel)
private theorem row8416 : Covered 8416 8417 :=
  one (certified_pair (j:=8416) (d:=105) p1133668793 p1133669003 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p1133938241 : Nat.Prime 1133938241 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (19, 1), (421, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p421 (.cons p443 .nil))))) (by decide +kernel)
private theorem p8161 : Nat.Prime 8161 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p69473 : Nat.Prime 69473 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p167 .nil))) (by decide +kernel)
private theorem p1133938307 : Nat.Prime 1133938307 :=
  certified_prime (a:=2) (f:=[(2, 1), (8161, 1), (69473, 1)]) (.cons p2 (.cons p8161 (.cons p69473 .nil))) (by decide +kernel)
private theorem row8417 : Covered 8417 8418 :=
  one (certified_pair (j:=8417) (d:=33) p1133938241 p1133938307 (by decide +kernel))
private theorem p4200769 : Nat.Prime 4200769 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 3), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1134207631 : Nat.Prime 1134207631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (4200769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4200769 .nil)))) (by decide +kernel)
private theorem p1134207733 : Nat.Prime 1134207733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (193, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p193 (.cons p1627 .nil)))))) (by decide +kernel)
private theorem row8418 : Covered 8418 8419 :=
  one (certified_pair (j:=8418) (d:=51) p1134207631 p1134207733 (by decide +kernel))
private theorem p49411 : Nat.Prime 49411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3458771 : Nat.Prime 3458771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (49411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p49411 .nil)))) (by decide +kernel)
private theorem p6917543 : Nat.Prime 6917543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3458771, 1)]) (.cons p2 (.cons p3458771 .nil)) (by decide +kernel)
private theorem p1134477053 : Nat.Prime 1134477053 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (6917543, 1)]) (.cons p2 (.cons p41 (.cons p6917543 .nil))) (by decide +kernel)
private theorem p27799 : Nat.Prime 27799 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (41, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1134477191 : Nat.Prime 1134477191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (53, 1), (27799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p27799 .nil)))))) (by decide +kernel)
private theorem row8419 : Covered 8419 8420 :=
  one (certified_pair (j:=8419) (d:=69) p1134477053 p1134477191 (by decide +kernel))
private theorem p18302363 : Nat.Prime 18302363 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (173, 1), (313, 1)]) (.cons p2 (.cons p13 (.cons p173 (.cons p313 .nil)))) (by decide +kernel)
private theorem p1134746507 : Nat.Prime 1134746507 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (18302363, 1)]) (.cons p2 (.cons p31 (.cons p18302363 .nil))) (by decide +kernel)
private theorem p260263 : Nat.Prime 260263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p761 .nil)))) (by decide +kernel)
private theorem p1134746681 : Nat.Prime 1134746681 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (109, 1), (260263, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p260263 .nil)))) (by decide +kernel)
private theorem row8420 : Covered 8420 8421 :=
  one (certified_pair (j:=8420) (d:=87) p1134746507 p1134746681 (by decide +kernel))
private theorem p11941 : Nat.Prime 11941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p1135015933 : Nat.Prime 1135015933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 2), (11941, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p11941 .nil)))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p1135016263 : Nat.Prime 1135016263 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (19, 1), (1553, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1553 (.cons p2137 .nil))))) (by decide +kernel)
private theorem row8421 : Covered 8421 8422 :=
  one (certified_pair (j:=8421) (d:=165) p1135015933 p1135016263 (by decide +kernel))
private theorem p46901 : Nat.Prime 46901 :=
  certified_prime (a:=11) (f:=[(2, 2), (5, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1135285607 : Nat.Prime 1135285607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (19, 1), (46901, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p46901 .nil))))) (by decide +kernel)
private theorem p86137 : Nat.Prime 86137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1135285661 : Nat.Prime 1135285661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (659, 1), (86137, 1)]) (.cons p2 (.cons p5 (.cons p659 (.cons p86137 .nil)))) (by decide +kernel)
private theorem row8422 : Covered 8422 8423 :=
  one (certified_pair (j:=8422) (d:=27) p1135285607 p1135285661 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p1135554803 : Nat.Prime 1135554803 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (1213, 1), (2099, 1)]) (.cons p2 (.cons p223 (.cons p1213 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p2838889 : Nat.Prime 2838889 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 4), (13, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1135555601 : Nat.Prime 1135555601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (2838889, 1)]) (.cons p2 (.cons p5 (.cons p2838889 .nil))) (by decide +kernel)
private theorem row8423 : Covered 8423 8424 :=
  one (certified_pair (j:=8423) (d:=399) p1135554803 p1135555601 (by decide +kernel))
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p32321 : Nat.Prime 32321 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p1135824583 : Nat.Prime 1135824583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5857, 1), (32321, 1)]) (.cons p2 (.cons p3 (.cons p5857 (.cons p32321 .nil)))) (by decide +kernel)
private theorem p1135825021 : Nat.Prime 1135825021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (29, 1), (131, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p131 (.cons p151 .nil))))))) (by decide +kernel)
private theorem row8424 : Covered 8424 8425 :=
  one (certified_pair (j:=8424) (d:=219) p1135824583 p1135825021 (by decide +kernel))
private theorem p1136094257 : Nat.Prime 1136094257 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (29, 1), (41, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p41 (.cons p61 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p49033 : Nat.Prime 49033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p1136094611 : Nat.Prime 1136094611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (331, 1), (49033, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p331 (.cons p49033 .nil))))) (by decide +kernel)
private theorem row8425 : Covered 8425 8426 :=
  one (certified_pair (j:=8425) (d:=177) p1136094257 p1136094611 (by decide +kernel))
private theorem p538051 : Nat.Prime 538051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p211 .nil))))) (by decide +kernel)
private theorem p284090929 : Nat.Prime 284090929 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (538051, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p538051 .nil)))) (by decide +kernel)
private theorem p1136363717 : Nat.Prime 1136363717 :=
  certified_prime (a:=2) (f:=[(2, 2), (284090929, 1)]) (.cons p2 (.cons p284090929 .nil)) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p149561 : Nat.Prime 149561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3739, 1)]) (.cons p2 (.cons p5 (.cons p3739 .nil))) (by decide +kernel)
private theorem p1136364479 : Nat.Prime 1136364479 :=
  certified_prime (a:=17) (f:=[(2, 1), (29, 1), (131, 1), (149561, 1)]) (.cons p2 (.cons p29 (.cons p131 (.cons p149561 .nil)))) (by decide +kernel)
private theorem row8426 : Covered 8426 8427 :=
  one (certified_pair (j:=8426) (d:=381) p1136363717 p1136364479 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p31573133 : Nat.Prime 31573133 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (107, 1), (1039, 1)]) (.cons p2 (.cons p71 (.cons p107 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p1136632789 : Nat.Prime 1136632789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (31573133, 1)]) (.cons p2 (.cons p3 (.cons p31573133 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p14572241 : Nat.Prime 14572241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (9587, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p9587 .nil)))) (by decide +kernel)
private theorem p1136634799 : Nat.Prime 1136634799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (14572241, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p14572241 .nil)))) (by decide +kernel)
private theorem row8427 : Covered 8427 8428 :=
  one (certified_pair (j:=8427) (d:=1005) p1136632789 p1136634799 (by decide +kernel))
private theorem p13063 : Nat.Prime 13063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p287387 : Nat.Prime 287387 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13063, 1)]) (.cons p2 (.cons p11 (.cons p13063 .nil))) (by decide +kernel)
private theorem p1136902973 : Nat.Prime 1136902973 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (43, 1), (287387, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p287387 .nil)))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p7591 : Nat.Prime 7591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1136904071 : Nat.Prime 1136904071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (881, 1), (7591, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p881 (.cons p7591 .nil))))) (by decide +kernel)
private theorem row8428 : Covered 8428 8429 :=
  one (certified_pair (j:=8428) (d:=549) p1136902973 p1136904071 (by decide +kernel))
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p53129 : Nat.Prime 53129 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (229, 1)]) (.cons p2 (.cons p29 (.cons p229 .nil))) (by decide +kernel)
private theorem p1137173117 : Nat.Prime 1137173117 :=
  certified_prime (a:=2) (f:=[(2, 2), (5351, 1), (53129, 1)]) (.cons p2 (.cons p5351 (.cons p53129 .nil))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p1137173447 : Nat.Prime 1137173447 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (67, 1), (313, 1), (1427, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p313 (.cons p1427 .nil))))) (by decide +kernel)
private theorem row8429 : Covered 8429 8430 :=
  one (certified_pair (j:=8429) (d:=165) p1137173117 p1137173447 (by decide +kernel))
private theorem p715373 : Nat.Prime 715373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (881, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p881 .nil)))) (by decide +kernel)
private theorem p1137443071 : Nat.Prime 1137443071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (715373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p715373 .nil))))) (by decide +kernel)
private theorem p1137443077 : Nat.Prime 1137443077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (11, 2), (73, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p73 .nil))))) (by decide +kernel)
private theorem row8430 : Covered 8430 8431 :=
  one (certified_pair (j:=8430) (d:=3) p1137443071 p1137443077 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p1137712727 : Nat.Prime 1137712727 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (3607, 1), (9277, 1)]) (.cons p2 (.cons p17 (.cons p3607 (.cons p9277 .nil)))) (by decide +kernel)
private theorem p284428267 : Nat.Prime 284428267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (347, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p347 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p1137713069 : Nat.Prime 1137713069 :=
  certified_prime (a:=2) (f:=[(2, 2), (284428267, 1)]) (.cons p2 (.cons p284428267 .nil)) (by decide +kernel)
private theorem row8431 : Covered 8431 8432 :=
  one (certified_pair (j:=8431) (d:=171) p1137712727 p1137713069 (by decide +kernel))
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p36923 : Nat.Prime 36923 :=
  certified_prime (a:=2) (f:=[(2, 1), (18461, 1)]) (.cons p2 (.cons p18461 .nil)) (by decide +kernel)
private theorem p73847 : Nat.Prime 73847 :=
  certified_prime (a:=5) (f:=[(2, 1), (36923, 1)]) (.cons p2 (.cons p36923 .nil)) (by decide +kernel)
private theorem p1137982271 : Nat.Prime 1137982271 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (67, 1), (73847, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p67 (.cons p73847 .nil))))) (by decide +kernel)
private theorem p951491 : Nat.Prime 951491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (29, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p193 .nil))))) (by decide +kernel)
private theorem p1137983237 : Nat.Prime 1137983237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (951491, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p951491 .nil)))) (by decide +kernel)
private theorem row8432 : Covered 8432 8433 :=
  one (certified_pair (j:=8432) (d:=483) p1137982271 p1137983237 (by decide +kernel))
private theorem p116243 : Nat.Prime 116243 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1394917 : Nat.Prime 1394917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (116243, 1)]) (.cons p2 (.cons p3 (.cons p116243 .nil))) (by decide +kernel)
private theorem p5579669 : Nat.Prime 5579669 :=
  certified_prime (a:=2) (f:=[(2, 2), (1394917, 1)]) (.cons p2 (.cons p1394917 .nil)) (by decide +kernel)
private theorem p1138252477 : Nat.Prime 1138252477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (5579669, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5579669 .nil)))) (by decide +kernel)
private theorem p12409 : Nat.Prime 12409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p31618133 : Nat.Prime 31618133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (12409, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p12409 .nil)))) (by decide +kernel)
private theorem p63236267 : Nat.Prime 63236267 :=
  certified_prime (a:=2) (f:=[(2, 1), (31618133, 1)]) (.cons p2 (.cons p31618133 .nil)) (by decide +kernel)
private theorem p1138252807 : Nat.Prime 1138252807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (63236267, 1)]) (.cons p2 (.cons p3 (.cons p63236267 .nil))) (by decide +kernel)
private theorem row8433 : Covered 8433 8434 :=
  one (certified_pair (j:=8433) (d:=165) p1138252477 p1138252807 (by decide +kernel))
private theorem p10177 : Nat.Prime 10177 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p1872569 : Nat.Prime 1872569 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (10177, 1)]) (.cons p2 (.cons p23 (.cons p10177 .nil))) (by decide +kernel)
private theorem p1138521953 : Nat.Prime 1138521953 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (1872569, 1)]) (.cons p2 (.cons p19 (.cons p1872569 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p113852317 : Nat.Prime 113852317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1151, 1), (8243, 1)]) (.cons p2 (.cons p3 (.cons p1151 (.cons p8243 .nil)))) (by decide +kernel)
private theorem p1138523171 : Nat.Prime 1138523171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (113852317, 1)]) (.cons p2 (.cons p5 (.cons p113852317 .nil))) (by decide +kernel)
private theorem row8434 : Covered 8434 8435 :=
  one (certified_pair (j:=8434) (d:=609) p1138521953 p1138523171 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1138792427 : Nat.Prime 1138792427 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (1733, 1), (4159, 1)]) (.cons p2 (.cons p79 (.cons p1733 (.cons p4159 .nil)))) (by decide +kernel)
private theorem p30449 : Nat.Prime 30449 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p173 .nil))) (by decide +kernel)
private theorem p1138792601 : Nat.Prime 1138792601 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (11, 1), (17, 1), (30449, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p30449 .nil))))) (by decide +kernel)
private theorem row8435 : Covered 8435 8436 :=
  one (certified_pair (j:=8435) (d:=87) p1138792427 p1138792601 (by decide +kernel))
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p107621 : Nat.Prime 107621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5381, 1)]) (.cons p2 (.cons p5 (.cons p5381 .nil))) (by decide +kernel)
private theorem p645727 : Nat.Prime 645727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (107621, 1)]) (.cons p2 (.cons p3 (.cons p107621 .nil))) (by decide +kernel)
private theorem p1139062429 : Nat.Prime 1139062429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (645727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p645727 .nil)))) (by decide +kernel)
private theorem p139591 : Nat.Prime 139591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p189843761 : Nat.Prime 189843761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (139591, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p139591 .nil)))) (by decide +kernel)
private theorem p1139062567 : Nat.Prime 1139062567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (189843761, 1)]) (.cons p2 (.cons p3 (.cons p189843761 .nil))) (by decide +kernel)
private theorem row8436 : Covered 8436 8437 :=
  one (certified_pair (j:=8436) (d:=69) p1139062429 p1139062567 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p44771 : Nat.Prime 44771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1139332409 : Nat.Prime 1139332409 :=
  certified_prime (a:=3) (f:=[(2, 3), (3181, 1), (44771, 1)]) (.cons p2 (.cons p3181 (.cons p44771 .nil))) (by decide +kernel)
private theorem p142416577 : Nat.Prime 142416577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (73, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p569666309 : Nat.Prime 569666309 :=
  certified_prime (a:=2) (f:=[(2, 2), (142416577, 1)]) (.cons p2 (.cons p142416577 .nil)) (by decide +kernel)
private theorem p1139332619 : Nat.Prime 1139332619 :=
  certified_prime (a:=2) (f:=[(2, 1), (569666309, 1)]) (.cons p2 (.cons p569666309 .nil)) (by decide +kernel)
private theorem row8437 : Covered 8437 8438 :=
  one (certified_pair (j:=8437) (d:=105) p1139332409 p1139332619 (by decide +kernel))
private theorem p1139601713 : Nat.Prime 1139601713 :=
  certified_prime (a:=3) (f:=[(2, 4), (239, 1), (298013, 1)]) (.cons p2 (.cons p239 (.cons p298013 .nil))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1139603411 : Nat.Prime 1139603411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (191, 1), (4931, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 (.cons p4931 .nil))))) (by decide +kernel)
private theorem row8438 : Covered 8438 8439 :=
  one (certified_pair (j:=8438) (d:=849) p1139601713 p1139603411 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p19489 : Nat.Prime 19489 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1139872633 : Nat.Prime 1139872633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2437, 1), (19489, 1)]) (.cons p2 (.cons p3 (.cons p2437 (.cons p19489 .nil)))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p1139872651 : Nat.Prime 1139872651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (557, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p557 (.cons p1949 .nil)))))) (by decide +kernel)
private theorem row8439 : Covered 8439 8440 :=
  one (certified_pair (j:=8439) (d:=9) p1139872633 p1139872651 (by decide +kernel))
private theorem p487657 : Nat.Prime 487657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p521 .nil)))) (by decide +kernel)
private theorem p1140142067 : Nat.Prime 1140142067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1), (487657, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p487657 .nil)))) (by decide +kernel)
private theorem p36637 : Nat.Prime 36637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1140143441 : Nat.Prime 1140143441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (389, 1), (36637, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p36637 .nil)))) (by decide +kernel)
private theorem row8440 : Covered 8440 8441 :=
  one (certified_pair (j:=8440) (d:=687) p1140142067 p1140143441 (by decide +kernel))
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9967 : Nat.Prime 9967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p39869 : Nat.Prime 39869 :=
  certified_prime (a:=2) (f:=[(2, 2), (9967, 1)]) (.cons p2 (.cons p9967 .nil)) (by decide +kernel)
private theorem p1140412877 : Nat.Prime 1140412877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7151, 1), (39869, 1)]) (.cons p2 (.cons p7151 (.cons p39869 .nil))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p225289 : Nat.Prime 225289 :=
  certified_prime (a:=43) (f:=[(2, 3), (3, 3), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1140412919 : Nat.Prime 1140412919 :=
  certified_prime (a:=7) (f:=[(2, 1), (2531, 1), (225289, 1)]) (.cons p2 (.cons p2531 (.cons p225289 .nil))) (by decide +kernel)
private theorem row8441 : Covered 8441 8442 :=
  one (certified_pair (j:=8441) (d:=21) p1140412877 p1140412919 (by decide +kernel))
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1140682951 : Nat.Prime 1140682951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (47, 1), (4903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 (.cons p4903 .nil)))))) (by decide +kernel)
private theorem p7921411 : Nat.Prime 7921411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 (.cons p563 .nil)))))) (by decide +kernel)
private theorem p95056933 : Nat.Prime 95056933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7921411, 1)]) (.cons p2 (.cons p3 (.cons p7921411 .nil))) (by decide +kernel)
private theorem p1140683197 : Nat.Prime 1140683197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (95056933, 1)]) (.cons p2 (.cons p3 (.cons p95056933 .nil))) (by decide +kernel)
private theorem row8442 : Covered 8442 8443 :=
  one (certified_pair (j:=8442) (d:=123) p1140682951 p1140683197 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p699113 : Nat.Prime 699113 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (2819, 1)]) (.cons p2 (.cons p31 (.cons p2819 .nil))) (by decide +kernel)
private theorem p1398227 : Nat.Prime 1398227 :=
  certified_prime (a:=2) (f:=[(2, 1), (699113, 1)]) (.cons p2 (.cons p699113 .nil)) (by decide +kernel)
private theorem p285238309 : Nat.Prime 285238309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1398227, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1398227 .nil)))) (by decide +kernel)
private theorem p1140953237 : Nat.Prime 1140953237 :=
  certified_prime (a:=2) (f:=[(2, 2), (285238309, 1)]) (.cons p2 (.cons p285238309 .nil)) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p18402473 : Nat.Prime 18402473 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (29, 1), (7211, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p7211 .nil)))) (by decide +kernel)
private theorem p1140953327 : Nat.Prime 1140953327 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (18402473, 1)]) (.cons p2 (.cons p31 (.cons p18402473 .nil))) (by decide +kernel)
private theorem row8443 : Covered 8443 8444 :=
  one (certified_pair (j:=8443) (d:=45) p1140953237 p1140953327 (by decide +kernel))
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p374909 : Nat.Prime 374909 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (4933, 1)]) (.cons p2 (.cons p19 (.cons p4933 .nil))) (by decide +kernel)
private theorem p1141222997 : Nat.Prime 1141222997 :=
  certified_prime (a:=2) (f:=[(2, 2), (761, 1), (374909, 1)]) (.cons p2 (.cons p761 (.cons p374909 .nil))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p128981 : Nat.Prime 128981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6449, 1)]) (.cons p2 (.cons p5 (.cons p6449 .nil))) (by decide +kernel)
private theorem p7222937 : Nat.Prime 7222937 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (128981, 1)]) (.cons p2 (.cons p7 (.cons p128981 .nil))) (by decide +kernel)
private theorem p1141224047 : Nat.Prime 1141224047 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (7222937, 1)]) (.cons p2 (.cons p79 (.cons p7222937 .nil))) (by decide +kernel)
private theorem row8444 : Covered 8444 8445 :=
  one (certified_pair (j:=8444) (d:=525) p1141222997 p1141224047 (by decide +kernel))
private theorem p13589209 : Nat.Prime 13589209 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (67, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p313 .nil)))) (by decide +kernel)
private theorem p1141493557 : Nat.Prime 1141493557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13589209, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13589209 .nil)))) (by decide +kernel)
private theorem p342791 : Nat.Prime 342791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p83 .nil))))) (by decide +kernel)
private theorem p1141494031 : Nat.Prime 1141494031 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (37, 1), (342791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p342791 .nil))))) (by decide +kernel)
private theorem row8445 : Covered 8445 8446 :=
  one (certified_pair (j:=8445) (d:=237) p1141493557 p1141494031 (by decide +kernel))
private theorem p18341 : Nat.Prime 18341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1141763933 : Nat.Prime 1141763933 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (197, 1), (18341, 1)]) (.cons p2 (.cons p79 (.cons p197 (.cons p18341 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p86249 : Nat.Prime 86249 :=
  certified_prime (a:=3) (f:=[(2, 3), (10781, 1)]) (.cons p2 (.cons p10781 .nil)) (by decide +kernel)
private theorem p1141764263 : Nat.Prime 1141764263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6619, 1), (86249, 1)]) (.cons p2 (.cons p6619 (.cons p86249 .nil))) (by decide +kernel)
private theorem row8446 : Covered 8446 8447 :=
  one (certified_pair (j:=8446) (d:=165) p1141763933 p1141764263 (by decide +kernel))
private theorem p1704529 : Nat.Prime 1704529 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p89 .nil))))) (by decide +kernel)
private theorem p1142034431 : Nat.Prime 1142034431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (67, 1), (1704529, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1704529 .nil)))) (by decide +kernel)
private theorem p1142034437 : Nat.Prime 1142034437 :=
  certified_prime (a:=3) (f:=[(2, 2), (61, 2), (277, 2)]) (.cons p2 (.cons p61 (.cons p277 .nil))) (by decide +kernel)
private theorem row8447 : Covered 8447 8448 :=
  one (certified_pair (j:=8447) (d:=3) p1142034431 p1142034437 (by decide +kernel))
private theorem p1142303941 : Nat.Prime 1142303941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (19, 1), (101, 1), (3307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p101 (.cons p3307 .nil)))))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p32159 : Nat.Prime 32159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2297, 1)]) (.cons p2 (.cons p7 (.cons p2297 .nil))) (by decide +kernel)
private theorem p64319 : Nat.Prime 64319 :=
  certified_prime (a:=13) (f:=[(2, 1), (32159, 1)]) (.cons p2 (.cons p32159 .nil)) (by decide +kernel)
private theorem p5145521 : Nat.Prime 5145521 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (64319, 1)]) (.cons p2 (.cons p5 (.cons p64319 .nil))) (by decide +kernel)
private theorem p1142305663 : Nat.Prime 1142305663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (5145521, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p5145521 .nil)))) (by decide +kernel)
private theorem row8448 : Covered 8448 8449 :=
  one (certified_pair (j:=8448) (d:=861) p1142303941 p1142305663 (by decide +kernel))
private theorem p12419291 : Nat.Prime 12419291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (83, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p1151 .nil))))) (by decide +kernel)
private theorem p1142574773 : Nat.Prime 1142574773 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (12419291, 1)]) (.cons p2 (.cons p23 (.cons p12419291 .nil))) (by decide +kernel)
private theorem p23087 : Nat.Prime 23087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1142575631 : Nat.Prime 1142575631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (101, 1), (23087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p23087 .nil))))) (by decide +kernel)
private theorem row8449 : Covered 8449 8450 :=
  one (certified_pair (j:=8449) (d:=429) p1142574773 p1142575631 (by decide +kernel))
private theorem p184211 : Nat.Prime 184211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 2), (109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p109 .nil)))) (by decide +kernel)
private theorem p12157927 : Nat.Prime 12157927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (184211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p184211 .nil)))) (by decide +kernel)
private theorem p1142845139 : Nat.Prime 1142845139 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (12157927, 1)]) (.cons p2 (.cons p47 (.cons p12157927 .nil))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p71427883 : Nat.Prime 71427883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2671, 1), (4457, 1)]) (.cons p2 (.cons p3 (.cons p2671 (.cons p4457 .nil)))) (by decide +kernel)
private theorem p1142846129 : Nat.Prime 1142846129 :=
  certified_prime (a:=3) (f:=[(2, 4), (71427883, 1)]) (.cons p2 (.cons p71427883 .nil)) (by decide +kernel)
private theorem row8450 : Covered 8450 8451 :=
  one (certified_pair (j:=8450) (d:=495) p1142845139 p1142846129 (by decide +kernel))
private theorem p3402127 : Nat.Prime 3402127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p1143114673 : Nat.Prime 1143114673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (3402127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3402127 .nil)))) (by decide +kernel)
private theorem p7056281 : Nat.Prime 7056281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p1143117523 : Nat.Prime 1143117523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7056281, 1)]) (.cons p2 (.cons p3 (.cons p7056281 .nil))) (by decide +kernel)
private theorem row8451 : Covered 8451 8452 :=
  one (certified_pair (j:=8451) (d:=1425) p1143114673 p1143117523 (by decide +kernel))
private theorem p27701 : Nat.Prime 27701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (277, 1)]) (.cons p2 (.cons p5 (.cons p277 .nil))) (by decide +kernel)
private theorem p1143386477 : Nat.Prime 1143386477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (607, 1), (27701, 1)]) (.cons p2 (.cons p17 (.cons p607 (.cons p27701 .nil)))) (by decide +kernel)
private theorem p3811289 : Nat.Prime 3811289 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (2819, 1)]) (.cons p2 (.cons p13 (.cons p2819 .nil))) (by decide +kernel)
private theorem p114338671 : Nat.Prime 114338671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3811289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3811289 .nil)))) (by decide +kernel)
private theorem p1143386711 : Nat.Prime 1143386711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (114338671, 1)]) (.cons p2 (.cons p5 (.cons p114338671 .nil))) (by decide +kernel)
private theorem row8452 : Covered 8452 8453 :=
  one (certified_pair (j:=8452) (d:=117) p1143386477 p1143386711 (by decide +kernel))
private theorem p10211221 : Nat.Prime 10211221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p1143656753 : Nat.Prime 1143656753 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (10211221, 1)]) (.cons p2 (.cons p7 (.cons p10211221 .nil))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p6727397 : Nat.Prime 6727397 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (53, 1), (2441, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p1143657491 : Nat.Prime 1143657491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (6727397, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p6727397 .nil)))) (by decide +kernel)
private theorem row8453 : Covered 8453 8454 :=
  one (certified_pair (j:=8453) (d:=369) p1143656753 p1143657491 (by decide +kernel))
private theorem p9532723 : Nat.Prime 9532723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (10663, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p10663 .nil)))) (by decide +kernel)
private theorem p1143926761 : Nat.Prime 1143926761 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (9532723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9532723 .nil)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p52177 : Nat.Prime 52177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p1087 .nil))) (by decide +kernel)
private theorem p21183863 : Nat.Prime 21183863 :=
  certified_prime (a:=15) (f:=[(2, 1), (7, 1), (29, 1), (52177, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p52177 .nil)))) (by decide +kernel)
private theorem p1143928603 : Nat.Prime 1143928603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (21183863, 1)]) (.cons p2 (.cons p3 (.cons p21183863 .nil))) (by decide +kernel)
private theorem row8454 : Covered 8454 8455 :=
  one (certified_pair (j:=8454) (d:=921) p1143926761 p1143928603 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p73553 : Nat.Prime 73553 :=
  certified_prime (a:=3) (f:=[(2, 4), (4597, 1)]) (.cons p2 (.cons p4597 .nil)) (by decide +kernel)
private theorem p147107 : Nat.Prime 147107 :=
  certified_prime (a:=2) (f:=[(2, 1), (73553, 1)]) (.cons p2 (.cons p73553 .nil)) (by decide +kernel)
private theorem p1144198247 : Nat.Prime 1144198247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3889, 1), (147107, 1)]) (.cons p2 (.cons p3889 (.cons p147107 .nil))) (by decide +kernel)
private theorem p1634569 : Nat.Prime 1634569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1144198301 : Nat.Prime 1144198301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (1634569, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1634569 .nil)))) (by decide +kernel)
private theorem row8455 : Covered 8455 8456 :=
  one (certified_pair (j:=8455) (d:=27) p1144198247 p1144198301 (by decide +kernel))
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p17939 : Nat.Prime 17939 :=
  certified_prime (a:=2) (f:=[(2, 1), (8969, 1)]) (.cons p2 (.cons p8969 .nil)) (by decide +kernel)
private theorem p35879 : Nat.Prime 35879 :=
  certified_prime (a:=7) (f:=[(2, 1), (17939, 1)]) (.cons p2 (.cons p17939 .nil)) (by decide +kernel)
private theorem p1144468343 : Nat.Prime 1144468343 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (389, 1), (35879, 1)]) (.cons p2 (.cons p41 (.cons p389 (.cons p35879 .nil)))) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p1144469453 : Nat.Prime 1144469453 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (3067, 1), (13327, 1)]) (.cons p2 (.cons p7 (.cons p3067 (.cons p13327 .nil)))) (by decide +kernel)
private theorem row8456 : Covered 8456 8457 :=
  one (certified_pair (j:=8456) (d:=555) p1144468343 p1144469453 (by decide +kernel))
private theorem p745273 : Nat.Prime 745273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p941 .nil)))) (by decide +kernel)
private theorem p1144739329 : Nat.Prime 1144739329 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (745273, 1)]) (.cons p2 (.cons p3 (.cons p745273 .nil))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1144739779 : Nat.Prime 1144739779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (19, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p19 (.cons p6491 .nil))))))) (by decide +kernel)
private theorem row8457 : Covered 8457 8458 :=
  one (certified_pair (j:=8457) (d:=225) p1144739329 p1144739779 (by decide +kernel))
private theorem p1145009951 : Nat.Prime 1145009951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (263, 1), (1777, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p932419 : Nat.Prime 932419 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (31, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p557 .nil)))) (by decide +kernel)
private theorem p1145010533 : Nat.Prime 1145010533 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (932419, 1)]) (.cons p2 (.cons p307 (.cons p932419 .nil))) (by decide +kernel)
private theorem row8458 : Covered 8458 8459 :=
  one (certified_pair (j:=8458) (d:=291) p1145009951 p1145010533 (by decide +kernel))
private theorem p1145280797 : Nat.Prime 1145280797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1223, 1), (21283, 1)]) (.cons p2 (.cons p11 (.cons p1223 (.cons p21283 .nil)))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1145281127 : Nat.Prime 1145281127 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (19, 1), (41, 1), (3931, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p41 (.cons p3931 .nil)))))) (by decide +kernel)
private theorem row8459 : Covered 8459 8460 :=
  one (certified_pair (j:=8459) (d:=165) p1145280797 p1145281127 (by decide +kernel))
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p1145551219 : Nat.Prime 1145551219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (89, 1), (7127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p89 (.cons p7127 .nil)))))) (by decide +kernel)
private theorem p19231 : Nat.Prime 19231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 .nil)))) (by decide +kernel)
private theorem p1145552209 : Nat.Prime 1145552209 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (17, 1), (73, 1), (19231, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p19231 .nil))))) (by decide +kernel)
private theorem row8460 : Covered 8460 8461 :=
  one (certified_pair (j:=8460) (d:=495) p1145551219 p1145552209 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p1145822309 : Nat.Prime 1145822309 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (599, 1), (6551, 1)]) (.cons p2 (.cons p73 (.cons p599 (.cons p6551 .nil)))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p143443 : Nat.Prime 143443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p613 .nil)))) (by decide +kernel)
private theorem p572911343 : Nat.Prime 572911343 :=
  certified_prime (a:=5) (f:=[(2, 1), (1997, 1), (143443, 1)]) (.cons p2 (.cons p1997 (.cons p143443 .nil))) (by decide +kernel)
private theorem p1145822687 : Nat.Prime 1145822687 :=
  certified_prime (a:=5) (f:=[(2, 1), (572911343, 1)]) (.cons p2 (.cons p572911343 .nil)) (by decide +kernel)
private theorem row8461 : Covered 8461 8462 :=
  one (certified_pair (j:=8461) (d:=189) p1145822309 p1145822687 (by decide +kernel))
private theorem p33301 : Nat.Prime 33301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p199807 : Nat.Prime 199807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (33301, 1)]) (.cons p2 (.cons p3 (.cons p33301 .nil))) (by decide +kernel)
private theorem p286523239 : Nat.Prime 286523239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (239, 1), (199807, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p199807 .nil)))) (by decide +kernel)
private theorem p1146092957 : Nat.Prime 1146092957 :=
  certified_prime (a:=2) (f:=[(2, 2), (286523239, 1)]) (.cons p2 (.cons p286523239 .nil)) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p13049 : Nat.Prime 13049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p233 .nil))) (by decide +kernel)
private theorem p1146093671 : Nat.Prime 1146093671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (8783, 1), (13049, 1)]) (.cons p2 (.cons p5 (.cons p8783 (.cons p13049 .nil)))) (by decide +kernel)
private theorem row8462 : Covered 8462 8463 :=
  one (certified_pair (j:=8462) (d:=357) p1146092957 p1146093671 (by decide +kernel))
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p1146363943 : Nat.Prime 1146363943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (821, 1), (7507, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p821 (.cons p7507 .nil))))) (by decide +kernel)
private theorem p303271 : Nat.Prime 303271 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p919 .nil))))) (by decide +kernel)
private theorem p1146364381 : Nat.Prime 1146364381 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (303271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p303271 .nil))))) (by decide +kernel)
private theorem row8463 : Covered 8463 8464 :=
  one (certified_pair (j:=8463) (d:=219) p1146363943 p1146364381 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p1146634991 : Nat.Prime 1146634991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (43, 1), (293, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p293 (.cons p479 .nil)))))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p109579 : Nat.Prime 109579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p2629897 : Nat.Prime 2629897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109579, 1)]) (.cons p2 (.cons p3 (.cons p109579 .nil))) (by decide +kernel)
private theorem p1146635093 : Nat.Prime 1146635093 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (2629897, 1)]) (.cons p2 (.cons p109 (.cons p2629897 .nil))) (by decide +kernel)
private theorem row8464 : Covered 8464 8465 :=
  one (certified_pair (j:=8464) (d:=51) p1146634991 p1146635093 (by decide +kernel))
private theorem p18439 : Nat.Prime 18439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p1146905801 : Nat.Prime 1146905801 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (311, 1), (18439, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p18439 .nil)))) (by decide +kernel)
private theorem p236573 : Nat.Prime 236573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (17, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5677753 : Nat.Prime 5677753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (236573, 1)]) (.cons p2 (.cons p3 (.cons p236573 .nil))) (by decide +kernel)
private theorem p1146906107 : Nat.Prime 1146906107 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (5677753, 1)]) (.cons p2 (.cons p101 (.cons p5677753 .nil))) (by decide +kernel)
private theorem row8465 : Covered 8465 8466 :=
  one (certified_pair (j:=8465) (d:=153) p1146905801 p1146906107 (by decide +kernel))
private theorem p13003 : Nat.Prime 13003 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 .nil)))) (by decide +kernel)
private theorem p1147176673 : Nat.Prime 1147176673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (919, 1), (13003, 1)]) (.cons p2 (.cons p3 (.cons p919 (.cons p13003 .nil)))) (by decide +kernel)
private theorem p300151 : Nat.Prime 300151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1147177123 : Nat.Prime 1147177123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (300151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p300151 .nil))))) (by decide +kernel)
private theorem row8466 : Covered 8466 8467 :=
  one (certified_pair (j:=8466) (d:=225) p1147176673 p1147177123 (by decide +kernel))
private theorem p9041 : Nat.Prime 9041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p31729 : Nat.Prime 31729 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p573723779 : Nat.Prime 573723779 :=
  certified_prime (a:=2) (f:=[(2, 1), (9041, 1), (31729, 1)]) (.cons p2 (.cons p9041 (.cons p31729 .nil))) (by decide +kernel)
private theorem p1147447559 : Nat.Prime 1147447559 :=
  certified_prime (a:=11) (f:=[(2, 1), (573723779, 1)]) (.cons p2 (.cons p573723779 .nil)) (by decide +kernel)
private theorem p9043 : Nat.Prime 9043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p286862047 : Nat.Prime 286862047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (311, 1), (9043, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p311 (.cons p9043 .nil))))) (by decide +kernel)
private theorem p1147448189 : Nat.Prime 1147448189 :=
  certified_prime (a:=2) (f:=[(2, 2), (286862047, 1)]) (.cons p2 (.cons p286862047 .nil)) (by decide +kernel)
private theorem row8467 : Covered 8467 8468 :=
  one (certified_pair (j:=8467) (d:=315) p1147447559 p1147448189 (by decide +kernel))
private theorem p1147718591 : Nat.Prime 1147718591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (43, 1), (1249, 1), (2137, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1249 (.cons p2137 .nil))))) (by decide +kernel)
private theorem p286929793 : Nat.Prime 286929793 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (19, 1), (13109, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p13109 .nil)))) (by decide +kernel)
private theorem p1147719173 : Nat.Prime 1147719173 :=
  certified_prime (a:=2) (f:=[(2, 2), (286929793, 1)]) (.cons p2 (.cons p286929793 .nil)) (by decide +kernel)
private theorem row8468 : Covered 8468 8469 :=
  one (certified_pair (j:=8468) (d:=291) p1147718591 p1147719173 (by decide +kernel))
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p335669 : Nat.Prime 335669 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (2707, 1)]) (.cons p2 (.cons p31 (.cons p2707 .nil))) (by decide +kernel)
private theorem p671339 : Nat.Prime 671339 :=
  certified_prime (a:=2) (f:=[(2, 1), (335669, 1)]) (.cons p2 (.cons p335669 .nil)) (by decide +kernel)
private theorem p1147989691 : Nat.Prime 1147989691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (671339, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p671339 .nil))))) (by decide +kernel)
private theorem p15137 : Nat.Prime 15137 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p23916461 : Nat.Prime 23916461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (15137, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p15137 .nil)))) (by decide +kernel)
private theorem p47832923 : Nat.Prime 47832923 :=
  certified_prime (a:=2) (f:=[(2, 1), (23916461, 1)]) (.cons p2 (.cons p23916461 .nil)) (by decide +kernel)
private theorem p1147990153 : Nat.Prime 1147990153 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (47832923, 1)]) (.cons p2 (.cons p3 (.cons p47832923 .nil))) (by decide +kernel)
private theorem row8469 : Covered 8469 8470 :=
  one (certified_pair (j:=8469) (d:=231) p1147989691 p1147990153 (by decide +kernel))
private theorem p826087 : Nat.Prime 826087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (131, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p1148260931 : Nat.Prime 1148260931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (139, 1), (826087, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p826087 .nil)))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1055387 : Nat.Prime 1055387 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1), (1801, 1)]) (.cons p2 (.cons p293 (.cons p1801 .nil))) (by decide +kernel)
private theorem p1148261057 : Nat.Prime 1148261057 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (1055387, 1)]) (.cons p2 (.cons p17 (.cons p1055387 .nil))) (by decide +kernel)
private theorem row8470 : Covered 8470 8471 :=
  one (certified_pair (j:=8470) (d:=63) p1148260931 p1148261057 (by decide +kernel))
private theorem p287132929 : Nat.Prime 287132929 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (461, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p811 .nil)))) (by decide +kernel)
private theorem p1148531717 : Nat.Prime 1148531717 :=
  certified_prime (a:=2) (f:=[(2, 2), (287132929, 1)]) (.cons p2 (.cons p287132929 .nil)) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p98773 : Nat.Prime 98773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8231, 1)]) (.cons p2 (.cons p3 (.cons p8231 .nil))) (by decide +kernel)
private theorem p33780367 : Nat.Prime 33780367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (98773, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p98773 .nil)))) (by decide +kernel)
private theorem p1148532479 : Nat.Prime 1148532479 :=
  certified_prime (a:=19) (f:=[(2, 1), (17, 1), (33780367, 1)]) (.cons p2 (.cons p17 (.cons p33780367 .nil))) (by decide +kernel)
private theorem row8471 : Covered 8471 8472 :=
  one (certified_pair (j:=8471) (d:=381) p1148531717 p1148532479 (by decide +kernel))
private theorem p1148803081 : Nat.Prime 1148803081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 2), (23, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p1153 .nil)))))) (by decide +kernel)
private theorem p1106747 : Nat.Prime 1106747 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 2), (197, 1)]) (.cons p2 (.cons p53 (.cons p197 .nil))) (by decide +kernel)
private theorem p1148803387 : Nat.Prime 1148803387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (173, 1), (1106747, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p1106747 .nil)))) (by decide +kernel)
private theorem row8472 : Covered 8472 8473 :=
  one (certified_pair (j:=8472) (d:=153) p1148803081 p1148803387 (by decide +kernel))
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p16943 : Nat.Prime 16943 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (197, 1)]) (.cons p2 (.cons p43 (.cons p197 .nil))) (by decide +kernel)
private theorem p1149074261 : Nat.Prime 1149074261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3391, 1), (16943, 1)]) (.cons p2 (.cons p5 (.cons p3391 (.cons p16943 .nil)))) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p1149074543 : Nat.Prime 1149074543 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (11, 1), (1223, 1), (6101, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1223 (.cons p6101 .nil))))) (by decide +kernel)
private theorem row8473 : Covered 8473 8474 :=
  one (certified_pair (j:=8473) (d:=141) p1149074261 p1149074543 (by decide +kernel))
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2414591 : Nat.Prime 2414591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (7789, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7789 .nil)))) (by decide +kernel)
private theorem p1149345317 : Nat.Prime 1149345317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (2414591, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2414591 .nil)))) (by decide +kernel)
private theorem p44205611 : Nat.Prime 44205611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (457, 1), (569, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p457 (.cons p569 .nil))))) (by decide +kernel)
private theorem p1149345887 : Nat.Prime 1149345887 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (44205611, 1)]) (.cons p2 (.cons p13 (.cons p44205611 .nil))) (by decide +kernel)
private theorem row8474 : Covered 8474 8475 :=
  one (certified_pair (j:=8474) (d:=285) p1149345317 p1149345887 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p136859 : Nat.Prime 136859 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (1669, 1)]) (.cons p2 (.cons p41 (.cons p1669 .nil))) (by decide +kernel)
private theorem p1916027 : Nat.Prime 1916027 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (136859, 1)]) (.cons p2 (.cons p7 (.cons p136859 .nil))) (by decide +kernel)
private theorem p1149616201 : Nat.Prime 1149616201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (1916027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1916027 .nil)))) (by decide +kernel)
private theorem p84481 : Nat.Prime 84481 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p63867637 : Nat.Prime 63867637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (84481, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p84481 .nil)))) (by decide +kernel)
private theorem p1149617467 : Nat.Prime 1149617467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (63867637, 1)]) (.cons p2 (.cons p3 (.cons p63867637 .nil))) (by decide +kernel)
private theorem row8475 : Covered 8475 8476 :=
  one (certified_pair (j:=8475) (d:=633) p1149616201 p1149617467 (by decide +kernel))
private theorem p1842769 : Nat.Prime 1842769 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (67, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p191 .nil)))) (by decide +kernel)
private theorem p22113229 : Nat.Prime 22113229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1842769, 1)]) (.cons p2 (.cons p3 (.cons p1842769 .nil))) (by decide +kernel)
private theorem p1149887909 : Nat.Prime 1149887909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (22113229, 1)]) (.cons p2 (.cons p13 (.cons p22113229 .nil))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p302443 : Nat.Prime 302443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p379 .nil))))) (by decide +kernel)
private theorem p1149888287 : Nat.Prime 1149888287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1901, 1), (302443, 1)]) (.cons p2 (.cons p1901 (.cons p302443 .nil))) (by decide +kernel)
private theorem row8476 : Covered 8476 8477 :=
  one (certified_pair (j:=8476) (d:=189) p1149887909 p1149888287 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p1150158941 : Nat.Prime 1150158941 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (2029, 1), (4049, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2029 (.cons p4049 .nil))))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1150159847 : Nat.Prime 1150159847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (97, 1), (179, 1), (3011, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p179 (.cons p3011 .nil))))) (by decide +kernel)
private theorem row8477 : Covered 8477 8478 :=
  one (certified_pair (j:=8477) (d:=453) p1150158941 p1150159847 (by decide +kernel))
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1150430191 : Nat.Prime 1150430191 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (53, 1), (7951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p53 (.cons p7951 .nil))))))) (by decide +kernel)
private theorem p988343 : Nat.Prime 988343 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (31, 1), (839, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p839 .nil)))) (by decide +kernel)
private theorem p1150431253 : Nat.Prime 1150431253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (988343, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p988343 .nil)))) (by decide +kernel)
private theorem row8478 : Covered 8478 8479 :=
  one (certified_pair (j:=8478) (d:=531) p1150430191 p1150431253 (by decide +kernel))
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p13229 : Nat.Prime 13229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3307, 1)]) (.cons p2 (.cons p3307 .nil)) (by decide +kernel)
private theorem p26459 : Nat.Prime 26459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13229, 1)]) (.cons p2 (.cons p13229 .nil)) (by decide +kernel)
private theorem p1150701911 : Nat.Prime 1150701911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4349, 1), (26459, 1)]) (.cons p2 (.cons p5 (.cons p4349 (.cons p26459 .nil)))) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p24019 : Nat.Prime 24019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p4003 .nil))) (by decide +kernel)
private theorem p1150702253 : Nat.Prime 1150702253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (59, 1), (24019, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p24019 .nil))))) (by decide +kernel)
private theorem row8479 : Covered 8479 8480 :=
  one (certified_pair (j:=8479) (d:=171) p1150701911 p1150702253 (by decide +kernel))
private theorem p217001 : Nat.Prime 217001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p33852157 : Nat.Prime 33852157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (217001, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p217001 .nil)))) (by decide +kernel)
private theorem p1150973339 : Nat.Prime 1150973339 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (33852157, 1)]) (.cons p2 (.cons p17 (.cons p33852157 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12377 : Nat.Prime 12377 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p99017 : Nat.Prime 99017 :=
  certified_prime (a:=3) (f:=[(2, 3), (12377, 1)]) (.cons p2 (.cons p12377 .nil)) (by decide +kernel)
private theorem p1150973609 : Nat.Prime 1150973609 :=
  certified_prime (a:=3) (f:=[(2, 3), (1453, 1), (99017, 1)]) (.cons p2 (.cons p1453 (.cons p99017 .nil))) (by decide +kernel)
private theorem row8480 : Covered 8480 8481 :=
  one (certified_pair (j:=8480) (d:=135) p1150973339 p1150973609 (by decide +kernel))
private theorem p6395803 : Nat.Prime 6395803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (197, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p773 .nil))))) (by decide +kernel)
private theorem p63958031 : Nat.Prime 63958031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6395803, 1)]) (.cons p2 (.cons p5 (.cons p6395803 .nil))) (by decide +kernel)
private theorem p1151244559 : Nat.Prime 1151244559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (63958031, 1)]) (.cons p2 (.cons p3 (.cons p63958031 .nil))) (by decide +kernel)
private theorem p15377 : Nat.Prime 15377 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 2)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p1151245237 : Nat.Prime 1151245237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (367, 1), (15377, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p367 (.cons p15377 .nil))))) (by decide +kernel)
private theorem row8481 : Covered 8481 8482 :=
  one (certified_pair (j:=8481) (d:=339) p1151244559 p1151245237 (by decide +kernel))
private theorem p535589 : Nat.Prime 535589 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (521, 1)]) (.cons p2 (.cons p257 (.cons p521 .nil))) (by decide +kernel)
private theorem p1151516351 : Nat.Prime 1151516351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (43, 1), (535589, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p535589 .nil)))) (by decide +kernel)
private theorem p1151516357 : Nat.Prime 1151516357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 4), (47, 2)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem row8482 : Covered 8482 8483 :=
  one (certified_pair (j:=8482) (d:=3) p1151516351 p1151516357 (by decide +kernel))
private theorem p17996683 : Nat.Prime 17996683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (257, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p257 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p1151787713 : Nat.Prime 1151787713 :=
  certified_prime (a:=3) (f:=[(2, 6), (17996683, 1)]) (.cons p2 (.cons p17996683 .nil)) (by decide +kernel)
private theorem p16001 : Nat.Prime 16001 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p32003 : Nat.Prime 32003 :=
  certified_prime (a:=2) (f:=[(2, 1), (16001, 1)]) (.cons p2 (.cons p16001 .nil)) (by decide +kernel)
private theorem p1151787971 : Nat.Prime 1151787971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (61, 1), (32003, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p61 (.cons p32003 .nil))))) (by decide +kernel)
private theorem row8483 : Covered 8483 8484 :=
  one (certified_pair (j:=8483) (d:=129) p1151787713 p1151787971 (by decide +kernel))
private theorem p1152059113 : Nat.Prime 1152059113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 8), (47, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p467 .nil)))) (by decide +kernel)
private theorem p33191 : Nat.Prime 33191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3319, 1)]) (.cons p2 (.cons p5 (.cons p3319 .nil))) (by decide +kernel)
private theorem p1152059611 : Nat.Prime 1152059611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (89, 1), (33191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p89 (.cons p33191 .nil)))))) (by decide +kernel)
private theorem row8484 : Covered 8484 8485 :=
  one (certified_pair (j:=8484) (d:=249) p1152059113 p1152059611 (by decide +kernel))
private theorem p129011 : Nat.Prime 129011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p97 .nil))))) (by decide +kernel)
private theorem p258023 : Nat.Prime 258023 :=
  certified_prime (a:=5) (f:=[(2, 1), (129011, 1)]) (.cons p2 (.cons p129011 .nil)) (by decide +kernel)
private theorem p1152330719 : Nat.Prime 1152330719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (29, 1), (258023, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p258023 .nil))))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1152331109 : Nat.Prime 1152331109 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2), (163, 1), (1291, 1)]) (.cons p2 (.cons p37 (.cons p163 (.cons p1291 .nil)))) (by decide +kernel)
private theorem row8485 : Covered 8485 8486 :=
  one (certified_pair (j:=8485) (d:=195) p1152330719 p1152331109 (by decide +kernel))
private theorem p12503 : Nat.Prime 12503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p46093 : Nat.Prime 46093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1152601559 : Nat.Prime 1152601559 :=
  certified_prime (a:=7) (f:=[(2, 1), (12503, 1), (46093, 1)]) (.cons p2 (.cons p12503 (.cons p46093 .nil))) (by decide +kernel)
private theorem p8861 : Nat.Prime 8861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p1152603437 : Nat.Prime 1152603437 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (1049, 1), (8861, 1)]) (.cons p2 (.cons p31 (.cons p1049 (.cons p8861 .nil)))) (by decide +kernel)
private theorem row8486 : Covered 8486 8487 :=
  one (certified_pair (j:=8486) (d:=939) p1152601559 p1152603437 (by decide +kernel))
private theorem p1152874081 : Nat.Prime 1152874081 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 3), (5, 1), (23, 1), (41, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p1152874147 : Nat.Prime 1152874147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (167, 1), (8783, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p167 (.cons p8783 .nil))))) (by decide +kernel)
private theorem row8487 : Covered 8487 8488 :=
  one (certified_pair (j:=8487) (d:=33) p1152874081 p1152874147 (by decide +kernel))
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p1153145363 : Nat.Prime 1153145363 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (1637, 1), (8191, 1)]) (.cons p2 (.cons p43 (.cons p1637 (.cons p8191 .nil)))) (by decide +kernel)
private theorem p9181 : Nat.Prime 9181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p91811 : Nat.Prime 91811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9181, 1)]) (.cons p2 (.cons p5 (.cons p9181 .nil))) (by decide +kernel)
private theorem p1153146161 : Nat.Prime 1153146161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (157, 1), (91811, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p91811 .nil)))) (by decide +kernel)
private theorem row8488 : Covered 8488 8489 :=
  one (certified_pair (j:=8488) (d:=399) p1153145363 p1153146161 (by decide +kernel))
private theorem p848101 : Nat.Prime 848101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p257 .nil))))) (by decide +kernel)
private theorem p1153417361 : Nat.Prime 1153417361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (848101, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p848101 .nil)))) (by decide +kernel)
private theorem p1153417523 : Nat.Prime 1153417523 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (137, 1), (379, 1), (383, 1)]) (.cons p2 (.cons p29 (.cons p137 (.cons p379 (.cons p383 .nil))))) (by decide +kernel)
private theorem row8489 : Covered 8489 8490 :=
  one (certified_pair (j:=8489) (d:=81) p1153417361 p1153417523 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p1153689091 : Nat.Prime 1153689091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (4057, 1), (9479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4057 (.cons p9479 .nil))))) (by decide +kernel)
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1153689217 : Nat.Prime 1153689217 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (601, 1), (4999, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p4999 .nil)))) (by decide +kernel)
private theorem row8490 : Covered 8490 8491 :=
  one (certified_pair (j:=8490) (d:=63) p1153689091 p1153689217 (by decide +kernel))
private theorem p152077 : Nat.Prime 152077 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1153960277 : Nat.Prime 1153960277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1), (152077, 1)]) (.cons p2 (.cons p7 (.cons p271 (.cons p152077 .nil)))) (by decide +kernel)
private theorem p3187739 : Nat.Prime 3187739 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p53 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1153961519 : Nat.Prime 1153961519 :=
  certified_prime (a:=7) (f:=[(2, 1), (181, 1), (3187739, 1)]) (.cons p2 (.cons p181 (.cons p3187739 .nil))) (by decide +kernel)
private theorem row8491 : Covered 8491 8492 :=
  one (certified_pair (j:=8491) (d:=621) p1153960277 p1153961519 (by decide +kernel))
private theorem p1154232341 : Nat.Prime 1154232341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (59, 1), (163, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 (.cons p163 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p155893 : Nat.Prime 155893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p935359 : Nat.Prime 935359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (155893, 1)]) (.cons p2 (.cons p3 (.cons p155893 .nil))) (by decide +kernel)
private theorem p1154233007 : Nat.Prime 1154233007 :=
  certified_prime (a:=5) (f:=[(2, 1), (617, 1), (935359, 1)]) (.cons p2 (.cons p617 (.cons p935359 .nil))) (by decide +kernel)
private theorem row8492 : Covered 8492 8493 :=
  one (certified_pair (j:=8492) (d:=333) p1154232341 p1154233007 (by decide +kernel))
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1154503387 : Nat.Prime 1154503387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (59, 1), (227, 1), (4789, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p227 (.cons p4789 .nil))))) (by decide +kernel)
private theorem p1154505577 : Nat.Prime 1154505577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (103, 1), (137, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p137 (.cons p487 .nil)))))) (by decide +kernel)
private theorem row8493 : Covered 8493 8494 :=
  one (certified_pair (j:=8493) (d:=1095) p1154503387 p1154505577 (by decide +kernel))
private theorem p1154776001 : Nat.Prime 1154776001 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 3), (7, 1), (17, 1), (1213, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p52667 : Nat.Prime 52667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1549, 1)]) (.cons p2 (.cons p17 (.cons p1549 .nil))) (by decide +kernel)
private theorem p1154776643 : Nat.Prime 1154776643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (577, 1), (52667, 1)]) (.cons p2 (.cons p19 (.cons p577 (.cons p52667 .nil)))) (by decide +kernel)
private theorem row8494 : Covered 8494 8495 :=
  one (certified_pair (j:=8494) (d:=321) p1154776001 p1154776643 (by decide +kernel))
private theorem p1155048107 : Nat.Prime 1155048107 :=
  certified_prime (a:=2) (f:=[(2, 1), (431, 1), (599, 1), (2237, 1)]) (.cons p2 (.cons p431 (.cons p599 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p130073 : Nat.Prime 130073 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (229, 1)]) (.cons p2 (.cons p71 (.cons p229 .nil))) (by decide +kernel)
private theorem p28876207 : Nat.Prime 28876207 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (130073, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p130073 .nil)))) (by decide +kernel)
private theorem p1155048281 : Nat.Prime 1155048281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (28876207, 1)]) (.cons p2 (.cons p5 (.cons p28876207 .nil))) (by decide +kernel)
private theorem row8495 : Covered 8495 8496 :=
  one (certified_pair (j:=8495) (d:=87) p1155048107 p1155048281 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p27507619 : Nat.Prime 27507619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (809, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p809 (.cons p1889 .nil)))) (by decide +kernel)
private theorem p1155319999 : Nat.Prime 1155319999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (27507619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27507619 .nil)))) (by decide +kernel)
private theorem p207941 : Nat.Prime 207941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p281 .nil)))) (by decide +kernel)
private theorem p1155320197 : Nat.Prime 1155320197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1), (207941, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p207941 .nil)))) (by decide +kernel)
private theorem row8496 : Covered 8496 8497 :=
  one (certified_pair (j:=8496) (d:=99) p1155319999 p1155320197 (by decide +kernel))
private theorem p21143 : Nat.Prime 21143 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (31, 2)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1155591809 : Nat.Prime 1155591809 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (61, 1), (21143, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p21143 .nil)))) (by decide +kernel)
private theorem p11933 : Nat.Prime 11933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (157, 1)]) (.cons p2 (.cons p19 (.cons p157 .nil))) (by decide +kernel)
private theorem p2147941 : Nat.Prime 2147941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11933 .nil)))) (by decide +kernel)
private theorem p1155592259 : Nat.Prime 1155592259 :=
  certified_prime (a:=2) (f:=[(2, 1), (269, 1), (2147941, 1)]) (.cons p2 (.cons p269 (.cons p2147941 .nil))) (by decide +kernel)
private theorem row8497 : Covered 8497 8498 :=
  one (certified_pair (j:=8497) (d:=225) p1155591809 p1155592259 (by decide +kernel))
private theorem p1399351 : Nat.Prime 1399351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p491 .nil))))) (by decide +kernel)
private theorem p1155863927 : Nat.Prime 1155863927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (59, 1), (1399351, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p1399351 .nil)))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p2700617 : Nat.Prime 2700617 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (3793, 1)]) (.cons p2 (.cons p89 (.cons p3793 .nil))) (by decide +kernel)
private theorem p1155864077 : Nat.Prime 1155864077 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (2700617, 1)]) (.cons p2 (.cons p107 (.cons p2700617 .nil))) (by decide +kernel)
private theorem row8498 : Covered 8498 8499 :=
  one (certified_pair (j:=8498) (d:=75) p1155863927 p1155864077 (by decide +kernel))
private theorem p1156135861 : Nat.Prime 1156135861 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (103, 1), (5669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p5669 .nil)))))) (by decide +kernel)
private theorem p13763 : Nat.Prime 13763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p27527 : Nat.Prime 27527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13763, 1)]) (.cons p2 (.cons p13763 .nil)) (by decide +kernel)
private theorem p550541 : Nat.Prime 550541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (27527, 1)]) (.cons p2 (.cons p5 (.cons p27527 .nil))) (by decide +kernel)
private theorem p27527051 : Nat.Prime 27527051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (550541, 1)]) (.cons p2 (.cons p5 (.cons p550541 .nil))) (by decide +kernel)
private theorem p1156136143 : Nat.Prime 1156136143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (27527051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27527051 .nil)))) (by decide +kernel)
private theorem row8499 : Covered 8499 8500 :=
  one (certified_pair (j:=8499) (d:=141) p1156135861 p1156136143 (by decide +kernel))
private theorem p1156407977 : Nat.Prime 1156407977 :=
  certified_prime (a:=3) (f:=[(2, 3), (4211, 1), (34327, 1)]) (.cons p2 (.cons p4211 (.cons p34327 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p17923 : Nat.Prime 17923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p71693 : Nat.Prime 71693 :=
  certified_prime (a:=2) (f:=[(2, 2), (17923, 1)]) (.cons p2 (.cons p17923 .nil)) (by decide +kernel)
private theorem p1156408091 : Nat.Prime 1156408091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1613, 1), (71693, 1)]) (.cons p2 (.cons p5 (.cons p1613 (.cons p71693 .nil)))) (by decide +kernel)
private theorem row8500 : Covered 8500 8501 :=
  one (certified_pair (j:=8500) (d:=57) p1156407977 p1156408091 (by decide +kernel))
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p18656129 : Nat.Prime 18656129 :=
  certified_prime (a:=3) (f:=[(2, 7), (23, 1), (6337, 1)]) (.cons p2 (.cons p23 (.cons p6337 .nil))) (by decide +kernel)
private theorem p1156679999 : Nat.Prime 1156679999 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (18656129, 1)]) (.cons p2 (.cons p31 (.cons p18656129 .nil))) (by decide +kernel)
private theorem p1424483 : Nat.Prime 1424483 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (173, 1), (179, 1)]) (.cons p2 (.cons p23 (.cons p173 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1156680197 : Nat.Prime 1156680197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (1424483, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1424483 .nil)))) (by decide +kernel)
private theorem row8501 : Covered 8501 8502 :=
  one (certified_pair (j:=8501) (d:=99) p1156679999 p1156680197 (by decide +kernel))
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2295539 : Nat.Prime 2295539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (7129, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p7129 .nil)))) (by decide +kernel)
private theorem p27546469 : Nat.Prime 27546469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2295539, 1)]) (.cons p2 (.cons p3 (.cons p2295539 .nil))) (by decide +kernel)
private theorem p1156951699 : Nat.Prime 1156951699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (27546469, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27546469 .nil)))) (by decide +kernel)
private theorem p454777 : Nat.Prime 454777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2707 .nil)))) (by decide +kernel)
private theorem p1156952689 : Nat.Prime 1156952689 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (53, 1), (454777, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p454777 .nil)))) (by decide +kernel)
private theorem row8502 : Covered 8502 8503 :=
  one (certified_pair (j:=8502) (d:=495) p1156951699 p1156952689 (by decide +kernel))
private theorem p1157224181 : Nat.Prime 1157224181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (41, 1), (83, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p83 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p83869 : Nat.Prime 83869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1157224463 : Nat.Prime 1157224463 :=
  certified_prime (a:=5) (f:=[(2, 1), (6899, 1), (83869, 1)]) (.cons p2 (.cons p6899 (.cons p83869 .nil))) (by decide +kernel)
private theorem row8503 : Covered 8503 8504 :=
  one (certified_pair (j:=8503) (d:=141) p1157224181 p1157224463 (by decide +kernel))
private theorem p925997 : Nat.Prime 925997 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (1279, 1)]) (.cons p2 (.cons p181 (.cons p1279 .nil))) (by decide +kernel)
private theorem p1157496251 : Nat.Prime 1157496251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (925997, 1)]) (.cons p2 (.cons p5 (.cons p925997 .nil))) (by decide +kernel)
private theorem p14767 : Nat.Prime 14767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p6290743 : Nat.Prime 6290743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (14767, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p14767 .nil)))) (by decide +kernel)
private theorem p1157496713 : Nat.Prime 1157496713 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (6290743, 1)]) (.cons p2 (.cons p23 (.cons p6290743 .nil))) (by decide +kernel)
private theorem row8504 : Covered 8504 8505 :=
  one (certified_pair (j:=8504) (d:=231) p1157496251 p1157496713 (by decide +kernel))
private theorem p39901 : Nat.Prime 39901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3112279 : Nat.Prime 3112279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (39901, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p39901 .nil)))) (by decide +kernel)
private theorem p1157767789 : Nat.Prime 1157767789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (3112279, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3112279 .nil)))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1157769559 : Nat.Prime 1157769559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (11, 1), (193, 1), (10099, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p10099 .nil))))) (by decide +kernel)
private theorem row8505 : Covered 8505 8506 :=
  one (certified_pair (j:=8505) (d:=885) p1157767789 p1157769559 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p21163 : Nat.Prime 21163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p3527 .nil))) (by decide +kernel)
private theorem p761869 : Nat.Prime 761869 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (21163, 1)]) (.cons p2 (.cons p3 (.cons p21163 .nil))) (by decide +kernel)
private theorem p579020441 : Nat.Prime 579020441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (761869, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p761869 .nil)))) (by decide +kernel)
private theorem p1158040883 : Nat.Prime 1158040883 :=
  certified_prime (a:=2) (f:=[(2, 1), (579020441, 1)]) (.cons p2 (.cons p579020441 .nil)) (by decide +kernel)
private theorem p34351 : Nat.Prime 34351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p1158040913 : Nat.Prime 1158040913 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 2), (43, 1), (34351, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p34351 .nil)))) (by decide +kernel)
private theorem row8506 : Covered 8506 8507 :=
  one (certified_pair (j:=8506) (d:=15) p1158040883 p1158040913 (by decide +kernel))
private theorem p42071 : Nat.Prime 42071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p84143 : Nat.Prime 84143 :=
  certified_prime (a:=5) (f:=[(2, 1), (42071, 1)]) (.cons p2 (.cons p42071 .nil)) (by decide +kernel)
private theorem p1158312539 : Nat.Prime 1158312539 :=
  certified_prime (a:=2) (f:=[(2, 1), (6883, 1), (84143, 1)]) (.cons p2 (.cons p6883 (.cons p84143 .nil))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p10163 : Nat.Prime 10163 :=
  certified_prime (a:=2) (f:=[(2, 1), (5081, 1)]) (.cons p2 (.cons p5081 .nil)) (by decide +kernel)
private theorem p20327 : Nat.Prime 20327 :=
  certified_prime (a:=5) (f:=[(2, 1), (10163, 1)]) (.cons p2 (.cons p10163 .nil)) (by decide +kernel)
private theorem p1158313769 : Nat.Prime 1158313769 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (419, 1), (20327, 1)]) (.cons p2 (.cons p17 (.cons p419 (.cons p20327 .nil)))) (by decide +kernel)
private theorem row8507 : Covered 8507 8508 :=
  one (certified_pair (j:=8507) (d:=615) p1158312539 p1158313769 (by decide +kernel))
private theorem p224011 : Nat.Prime 224011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p131 .nil))))) (by decide +kernel)
private theorem p1158584893 : Nat.Prime 1158584893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (431, 1), (224011, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p224011 .nil)))) (by decide +kernel)
private theorem p1016303 : Nat.Prime 1016303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (229, 1), (317, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p317 .nil)))) (by decide +kernel)
private theorem p2032607 : Nat.Prime 2032607 :=
  certified_prime (a:=5) (f:=[(2, 1), (1016303, 1)]) (.cons p2 (.cons p1016303 .nil)) (by decide +kernel)
private theorem p1158585991 : Nat.Prime 1158585991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (2032607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2032607 .nil))))) (by decide +kernel)
private theorem row8508 : Covered 8508 8509 :=
  one (certified_pair (j:=8508) (d:=549) p1158584893 p1158585991 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1158857753 : Nat.Prime 1158857753 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1993, 1), (5591, 1)]) (.cons p2 (.cons p13 (.cons p1993 (.cons p5591 .nil)))) (by decide +kernel)
private theorem p16555111 : Nat.Prime 16555111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p17 (.cons p227 .nil))))))) (by decide +kernel)
private theorem p1158857771 : Nat.Prime 1158857771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (16555111, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16555111 .nil)))) (by decide +kernel)
private theorem row8509 : Covered 8509 8510 :=
  one (certified_pair (j:=8509) (d:=9) p1158857753 p1158857771 (by decide +kernel))
private theorem p13477 : Nat.Prime 13477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p1123 .nil))) (by decide +kernel)
private theorem p1159129817 : Nat.Prime 1159129817 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (827, 1), (13477, 1)]) (.cons p2 (.cons p13 (.cons p827 (.cons p13477 .nil)))) (by decide +kernel)
private theorem p482971 : Nat.Prime 482971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p947 .nil))))) (by decide +kernel)
private theorem p115913041 : Nat.Prime 115913041 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (482971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p482971 .nil)))) (by decide +kernel)
private theorem p1159130411 : Nat.Prime 1159130411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (115913041, 1)]) (.cons p2 (.cons p5 (.cons p115913041 .nil))) (by decide +kernel)
private theorem row8510 : Covered 8510 8511 :=
  one (certified_pair (j:=8510) (d:=297) p1159129817 p1159130411 (by decide +kernel))
private theorem p33391 : Nat.Prime 33391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1159402303 : Nat.Prime 1159402303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (643, 1), (33391, 1)]) (.cons p2 (.cons p3 (.cons p643 (.cons p33391 .nil)))) (by decide +kernel)
private theorem p44959 : Nat.Prime 44959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1159402693 : Nat.Prime 1159402693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (307, 1), (44959, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 (.cons p44959 .nil))))) (by decide +kernel)
private theorem row8511 : Covered 8511 8512 :=
  one (certified_pair (j:=8511) (d:=195) p1159402303 p1159402693 (by decide +kernel))
private theorem p1159674491 : Nat.Prime 1159674491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (199, 1), (1949, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p199 (.cons p1949 .nil)))))) (by decide +kernel)
private theorem p91921 : Nat.Prime 91921 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p1159675337 : Nat.Prime 1159675337 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (83, 1), (91921, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p91921 .nil)))) (by decide +kernel)
private theorem row8512 : Covered 8512 8513 :=
  one (certified_pair (j:=8512) (d:=423) p1159674491 p1159675337 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p302227 : Nat.Prime 302227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (2963, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2963 .nil)))) (by decide +kernel)
private theorem p1159947227 : Nat.Prime 1159947227 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (101, 1), (302227, 1)]) (.cons p2 (.cons p19 (.cons p101 (.cons p302227 .nil)))) (by decide +kernel)
private theorem p5178337 : Nat.Prime 5178337 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (17, 1), (19, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p167 .nil))))) (by decide +kernel)
private theorem p144993437 : Nat.Prime 144993437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (5178337, 1)]) (.cons p2 (.cons p7 (.cons p5178337 .nil))) (by decide +kernel)
private theorem p1159947497 : Nat.Prime 1159947497 :=
  certified_prime (a:=3) (f:=[(2, 3), (144993437, 1)]) (.cons p2 (.cons p144993437 .nil)) (by decide +kernel)
private theorem row8513 : Covered 8513 8514 :=
  one (certified_pair (j:=8513) (d:=135) p1159947227 p1159947497 (by decide +kernel))
private theorem p690607 : Nat.Prime 690607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1160219761 : Nat.Prime 1160219761 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (690607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p690607 .nil))))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p193369987 : Nat.Prime 193369987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1699, 1), (6323, 1)]) (.cons p2 (.cons p3 (.cons p1699 (.cons p6323 .nil)))) (by decide +kernel)
private theorem p1160219923 : Nat.Prime 1160219923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (193369987, 1)]) (.cons p2 (.cons p3 (.cons p193369987 .nil))) (by decide +kernel)
private theorem row8514 : Covered 8514 8515 :=
  one (certified_pair (j:=8514) (d:=81) p1160219761 p1160219923 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p1160492321 : Nat.Prime 1160492321 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1), (131, 1), (4259, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p131 (.cons p4259 .nil))))) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p1160492387 : Nat.Prime 1160492387 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (5273, 1), (6473, 1)]) (.cons p2 (.cons p17 (.cons p5273 (.cons p6473 .nil)))) (by decide +kernel)
private theorem row8515 : Covered 8515 8516 :=
  one (certified_pair (j:=8515) (d:=33) p1160492321 p1160492387 (by decide +kernel))
private theorem p112303 : Nat.Prime 112303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p367 .nil)))) (by decide +kernel)
private theorem p1160763809 : Nat.Prime 1160763809 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (19, 1), (112303, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p112303 .nil)))) (by decide +kernel)
private theorem p45613 : Nat.Prime 45613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p182453 : Nat.Prime 182453 :=
  certified_prime (a:=2) (f:=[(2, 2), (45613, 1)]) (.cons p2 (.cons p45613 .nil)) (by decide +kernel)
private theorem p1160765987 : Nat.Prime 1160765987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3181, 1), (182453, 1)]) (.cons p2 (.cons p3181 (.cons p182453 .nil))) (by decide +kernel)
private theorem row8516 : Covered 8516 8517 :=
  one (certified_pair (j:=8516) (d:=1089) p1160763809 p1160765987 (by decide +kernel))
private theorem p21031 : Nat.Prime 21031 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p701 .nil)))) (by decide +kernel)
private theorem p1161037387 : Nat.Prime 1161037387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3067, 1), (21031, 1)]) (.cons p2 (.cons p3 (.cons p3067 (.cons p21031 .nil)))) (by decide +kernel)
private theorem p84871 : Nat.Prime 84871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p509227 : Nat.Prime 509227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (84871, 1)]) (.cons p2 (.cons p3 (.cons p84871 .nil))) (by decide +kernel)
private theorem p1161037561 : Nat.Prime 1161037561 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (509227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p509227 .nil))))) (by decide +kernel)
private theorem row8517 : Covered 8517 8518 :=
  one (certified_pair (j:=8517) (d:=87) p1161037387 p1161037561 (by decide +kernel))
private theorem p52691 : Nat.Prime 52691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p479 .nil)))) (by decide +kernel)
private theorem p1161309641 : Nat.Prime 1161309641 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (29, 1), (52691, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p52691 .nil))))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p580655261 : Nat.Prime 580655261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1381, 1), (21023, 1)]) (.cons p2 (.cons p5 (.cons p1381 (.cons p21023 .nil)))) (by decide +kernel)
private theorem p1161310523 : Nat.Prime 1161310523 :=
  certified_prime (a:=2) (f:=[(2, 1), (580655261, 1)]) (.cons p2 (.cons p580655261 .nil)) (by decide +kernel)
private theorem row8518 : Covered 8518 8519 :=
  one (certified_pair (j:=8518) (d:=441) p1161309641 p1161310523 (by decide +kernel))
private theorem p1161582467 : Nat.Prime 1161582467 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (193, 1), (317, 1), (863, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p317 (.cons p863 .nil))))) (by decide +kernel)
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p567179 : Nat.Prime 567179 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (4649, 1)]) (.cons p2 (.cons p61 (.cons p4649 .nil))) (by decide +kernel)
private theorem p4537433 : Nat.Prime 4537433 :=
  certified_prime (a:=3) (f:=[(2, 3), (567179, 1)]) (.cons p2 (.cons p567179 .nil)) (by decide +kernel)
private theorem p9074867 : Nat.Prime 9074867 :=
  certified_prime (a:=2) (f:=[(2, 1), (4537433, 1)]) (.cons p2 (.cons p4537433 .nil)) (by decide +kernel)
private theorem p1161582977 : Nat.Prime 1161582977 :=
  certified_prime (a:=3) (f:=[(2, 7), (9074867, 1)]) (.cons p2 (.cons p9074867 .nil)) (by decide +kernel)
private theorem row8519 : Covered 8519 8520 :=
  one (certified_pair (j:=8519) (d:=255) p1161582467 p1161582977 (by decide +kernel))
private theorem p130399 : Nat.Prime 130399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1161855091 : Nat.Prime 1161855091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 1), (11, 1), (130399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p130399 .nil))))) (by decide +kernel)
private theorem p16267 : Nat.Prime 16267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p780817 : Nat.Prime 780817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (16267, 1)]) (.cons p2 (.cons p3 (.cons p16267 .nil))) (by decide +kernel)
private theorem p1161855697 : Nat.Prime 1161855697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (780817, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p780817 .nil)))) (by decide +kernel)
private theorem row8520 : Covered 8520 8521 :=
  one (certified_pair (j:=8520) (d:=303) p1161855091 p1161855697 (by decide +kernel))
private theorem p1162127957 : Nat.Prime 1162127957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 2), (59, 1), (1549, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p59 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p1162128239 : Nat.Prime 1162128239 :=
  certified_prime (a:=17) (f:=[(2, 1), (181, 1), (307, 1), (10457, 1)]) (.cons p2 (.cons p181 (.cons p307 (.cons p10457 .nil)))) (by decide +kernel)
private theorem row8521 : Covered 8521 8522 :=
  one (certified_pair (j:=8521) (d:=141) p1162127957 p1162128239 (by decide +kernel))
private theorem p1162400669 : Nat.Prime 1162400669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (1069, 1), (1901, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1069 (.cons p1901 .nil))))) (by decide +kernel)
private theorem p14389 : Nat.Prime 14389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p52836409 : Nat.Prime 52836409 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (17, 1), (14389, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p14389 .nil)))) (by decide +kernel)
private theorem p1162400999 : Nat.Prime 1162400999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (52836409, 1)]) (.cons p2 (.cons p11 (.cons p52836409 .nil))) (by decide +kernel)
private theorem row8522 : Covered 8522 8523 :=
  one (certified_pair (j:=8522) (d:=165) p1162400669 p1162400999 (by decide +kernel))
private theorem p61129 : Nat.Prime 61129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p1162673581 : Nat.Prime 1162673581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (317, 1), (61129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 (.cons p61129 .nil))))) (by decide +kernel)
private theorem p1162673623 : Nat.Prime 1162673623 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (11, 1), (17, 1), (97, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p97 (.cons p1187 .nil)))))) (by decide +kernel)
private theorem row8523 : Covered 8523 8524 :=
  one (certified_pair (j:=8523) (d:=21) p1162673581 p1162673623 (by decide +kernel))
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p581472863 : Nat.Prime 581472863 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (61, 1), (139, 1), (2017, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p139 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p1162945727 : Nat.Prime 1162945727 :=
  certified_prime (a:=5) (f:=[(2, 1), (581472863, 1)]) (.cons p2 (.cons p581472863 .nil)) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p552731 : Nat.Prime 552731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p1105463 : Nat.Prime 1105463 :=
  certified_prime (a:=5) (f:=[(2, 1), (552731, 1)]) (.cons p2 (.cons p552731 .nil)) (by decide +kernel)
private theorem p1162947077 : Nat.Prime 1162947077 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (1105463, 1)]) (.cons p2 (.cons p263 (.cons p1105463 .nil))) (by decide +kernel)
private theorem row8524 : Covered 8524 8525 :=
  one (certified_pair (j:=8524) (d:=675) p1162945727 p1162947077 (by decide +kernel))
private theorem p1163219171 : Nat.Prime 1163219171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (103, 1), (281, 1), (4019, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p281 (.cons p4019 .nil))))) (by decide +kernel)
private theorem p1580461 : Nat.Prime 1580461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (53, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p1163219297 : Nat.Prime 1163219297 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (1580461, 1)]) (.cons p2 (.cons p23 (.cons p1580461 .nil))) (by decide +kernel)
private theorem row8525 : Covered 8525 8526 :=
  one (certified_pair (j:=8525) (d:=63) p1163219171 p1163219297 (by decide +kernel))
private theorem p31873 : Nat.Prime 31873 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1163491993 : Nat.Prime 1163491993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 2), (31873, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31873 .nil)))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p119627 : Nat.Prime 119627 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1163492203 : Nat.Prime 1163492203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1621, 1), (119627, 1)]) (.cons p2 (.cons p3 (.cons p1621 (.cons p119627 .nil)))) (by decide +kernel)
private theorem row8526 : Covered 8526 8527 :=
  one (certified_pair (j:=8526) (d:=105) p1163491993 p1163492203 (by decide +kernel))
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p52898353 : Nat.Prime 52898353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 2), (6521, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6521 .nil)))) (by decide +kernel)
private theorem p1163763767 : Nat.Prime 1163763767 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (52898353, 1)]) (.cons p2 (.cons p11 (.cons p52898353 .nil))) (by decide +kernel)
private theorem p348433 : Nat.Prime 348433 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1163766221 : Nat.Prime 1163766221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (167, 1), (348433, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p348433 .nil)))) (by decide +kernel)
private theorem row8527 : Covered 8527 8528 :=
  one (certified_pair (j:=8527) (d:=1227) p1163763767 p1163766221 (by decide +kernel))
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p309091 : Nat.Prime 309091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (10303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10303 .nil)))) (by decide +kernel)
private theorem p1164036707 : Nat.Prime 1164036707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (269, 1), (309091, 1)]) (.cons p2 (.cons p7 (.cons p269 (.cons p309091 .nil)))) (by decide +kernel)
private theorem p279817 : Nat.Prime 279817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (89, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2798171 : Nat.Prime 2798171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (279817, 1)]) (.cons p2 (.cons p5 (.cons p279817 .nil))) (by decide +kernel)
private theorem p1164039137 : Nat.Prime 1164039137 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (2798171, 1)]) (.cons p2 (.cons p13 (.cons p2798171 .nil))) (by decide +kernel)
private theorem row8528 : Covered 8528 8529 :=
  one (certified_pair (j:=8528) (d:=1215) p1164036707 p1164039137 (by decide +kernel))
private theorem p3804937 : Nat.Prime 3804937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (61, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 (.cons p113 .nil))))) (by decide +kernel)
private theorem p1164310723 : Nat.Prime 1164310723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (3804937, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3804937 .nil)))) (by decide +kernel)
private theorem p151603 : Nat.Prime 151603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (2297, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2297 .nil)))) (by decide +kernel)
private theorem p1164311041 : Nat.Prime 1164311041 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (5, 1), (151603, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151603 .nil)))) (by decide +kernel)
private theorem row8529 : Covered 8529 8530 :=
  one (certified_pair (j:=8529) (d:=159) p1164310723 p1164311041 (by decide +kernel))
private theorem p38923 : Nat.Prime 38923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p155693 : Nat.Prime 155693 :=
  certified_prime (a:=2) (f:=[(2, 2), (38923, 1)]) (.cons p2 (.cons p38923 .nil)) (by decide +kernel)
private theorem p58229183 : Nat.Prime 58229183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (155693, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p155693 .nil)))) (by decide +kernel)
private theorem p1164583661 : Nat.Prime 1164583661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (58229183, 1)]) (.cons p2 (.cons p5 (.cons p58229183 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p10709 : Nat.Prime 10709 :=
  certified_prime (a:=2) (f:=[(2, 2), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p663959 : Nat.Prime 663959 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (10709, 1)]) (.cons p2 (.cons p31 (.cons p10709 .nil))) (by decide +kernel)
private theorem p1164584087 : Nat.Prime 1164584087 :=
  certified_prime (a:=5) (f:=[(2, 1), (877, 1), (663959, 1)]) (.cons p2 (.cons p877 (.cons p663959 .nil))) (by decide +kernel)
private theorem row8530 : Covered 8530 8531 :=
  one (certified_pair (j:=8530) (d:=213) p1164583661 p1164584087 (by decide +kernel))
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10429 : Nat.Prime 10429 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1164856727 : Nat.Prime 1164856727 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (5077, 1), (10429, 1)]) (.cons p2 (.cons p11 (.cons p5077 (.cons p10429 .nil)))) (by decide +kernel)
private theorem p417811 : Nat.Prime 417811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p733 .nil))))) (by decide +kernel)
private theorem p1164857069 : Nat.Prime 1164857069 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (417811, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p417811 .nil)))) (by decide +kernel)
private theorem row8531 : Covered 8531 8532 :=
  one (certified_pair (j:=8531) (d:=171) p1164856727 p1164857069 (by decide +kernel))
private theorem p19418827 : Nat.Prime 19418827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (401, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 (.cons p1153 .nil))))) (by decide +kernel)
private theorem p1165129621 : Nat.Prime 1165129621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (19418827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19418827 .nil)))) (by decide +kernel)
private theorem p194188381 : Nat.Prime 194188381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1409, 1), (2297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1409 (.cons p2297 .nil))))) (by decide +kernel)
private theorem p1165130287 : Nat.Prime 1165130287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (194188381, 1)]) (.cons p2 (.cons p3 (.cons p194188381 .nil))) (by decide +kernel)
private theorem row8532 : Covered 8532 8533 :=
  one (certified_pair (j:=8532) (d:=333) p1165129621 p1165130287 (by decide +kernel))
private theorem p261301 : Nat.Prime 261301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p67 .nil))))) (by decide +kernel)
private theorem p2613011 : Nat.Prime 2613011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (261301, 1)]) (.cons p2 (.cons p5 (.cons p261301 .nil))) (by decide +kernel)
private theorem p1165402907 : Nat.Prime 1165402907 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (2613011, 1)]) (.cons p2 (.cons p223 (.cons p2613011 .nil))) (by decide +kernel)
private theorem p1224163 : Nat.Prime 1224163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p1165403177 : Nat.Prime 1165403177 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (1224163, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1224163 .nil)))) (by decide +kernel)
private theorem row8533 : Covered 8533 8534 :=
  one (certified_pair (j:=8533) (d:=135) p1165402907 p1165403177 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1165675853 : Nat.Prime 1165675853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1), (313, 1), (1597, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p313 (.cons p1597 .nil))))) (by decide +kernel)
private theorem p30781 : Nat.Prime 30781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1165676471 : Nat.Prime 1165676471 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (541, 1), (30781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p541 (.cons p30781 .nil))))) (by decide +kernel)
private theorem row8534 : Covered 8534 8535 :=
  one (certified_pair (j:=8534) (d:=309) p1165675853 p1165676471 (by decide +kernel))
private theorem p220573 : Nat.Prime 220573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p557 .nil)))) (by decide +kernel)
private theorem p1165948879 : Nat.Prime 1165948879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (881, 1), (220573, 1)]) (.cons p2 (.cons p3 (.cons p881 (.cons p220573 .nil)))) (by decide +kernel)
private theorem p1165949749 : Nat.Prime 1165949749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1069, 1), (10099, 1)]) (.cons p2 (.cons p3 (.cons p1069 (.cons p10099 .nil)))) (by decide +kernel)
private theorem row8535 : Covered 8535 8536 :=
  one (certified_pair (j:=8535) (d:=435) p1165948879 p1165949749 (by decide +kernel))
private theorem p192319 : Nat.Prime 192319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p241 .nil))))) (by decide +kernel)
private theorem p1166222417 : Nat.Prime 1166222417 :=
  certified_prime (a:=3) (f:=[(2, 4), (379, 1), (192319, 1)]) (.cons p2 (.cons p379 (.cons p192319 .nil))) (by decide +kernel)
private theorem p4287583 : Nat.Prime 4287583 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (13, 1), (73, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p251 .nil))))) (by decide +kernel)
private theorem p583111289 : Nat.Prime 583111289 :=
  certified_prime (a:=7) (f:=[(2, 3), (17, 1), (4287583, 1)]) (.cons p2 (.cons p17 (.cons p4287583 .nil))) (by decide +kernel)
private theorem p1166222579 : Nat.Prime 1166222579 :=
  certified_prime (a:=2) (f:=[(2, 1), (583111289, 1)]) (.cons p2 (.cons p583111289 .nil)) (by decide +kernel)
private theorem row8536 : Covered 8536 8537 :=
  one (certified_pair (j:=8536) (d:=81) p1166222417 p1166222579 (by decide +kernel))
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p14897 : Nat.Prime 14897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p145811837 : Nat.Prime 145811837 :=
  certified_prime (a:=2) (f:=[(2, 2), (2447, 1), (14897, 1)]) (.cons p2 (.cons p2447 (.cons p14897 .nil))) (by decide +kernel)
private theorem p1166494697 : Nat.Prime 1166494697 :=
  certified_prime (a:=3) (f:=[(2, 3), (145811837, 1)]) (.cons p2 (.cons p145811837 .nil)) (by decide +kernel)
private theorem p308597 : Nat.Prime 308597 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (431, 1)]) (.cons p2 (.cons p179 (.cons p431 .nil))) (by decide +kernel)
private theorem p16664239 : Nat.Prime 16664239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (308597, 1)]) (.cons p2 (.cons p3 (.cons p308597 .nil))) (by decide +kernel)
private theorem p1166496731 : Nat.Prime 1166496731 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (16664239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p16664239 .nil)))) (by decide +kernel)
private theorem row8537 : Covered 8537 8538 :=
  one (certified_pair (j:=8537) (d:=1017) p1166494697 p1166496731 (by decide +kernel))
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p45329 : Nat.Prime 45329 :=
  certified_prime (a:=3) (f:=[(2, 4), (2833, 1)]) (.cons p2 (.cons p2833 .nil)) (by decide +kernel)
private theorem p3535663 : Nat.Prime 3535663 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (45329, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p45329 .nil)))) (by decide +kernel)
private theorem p1166768791 : Nat.Prime 1166768791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (3535663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3535663 .nil))))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p1166769133 : Nat.Prime 1166769133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (1049, 1), (1571, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1049 (.cons p1571 .nil))))) (by decide +kernel)
private theorem row8538 : Covered 8538 8539 :=
  one (certified_pair (j:=8538) (d:=171) p1166768791 p1166769133 (by decide +kernel))
private theorem p1167042203 : Nat.Prime 1167042203 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (1451, 1), (2699, 1)]) (.cons p2 (.cons p149 (.cons p1451 (.cons p2699 .nil)))) (by decide +kernel)
private theorem p29176057 : Nat.Prime 29176057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1), (61, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p61 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p1167042281 : Nat.Prime 1167042281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29176057, 1)]) (.cons p2 (.cons p5 (.cons p29176057 .nil))) (by decide +kernel)
private theorem row8539 : Covered 8539 8540 :=
  one (certified_pair (j:=8539) (d:=39) p1167042203 p1167042281 (by decide +kernel))
private theorem p28517 : Nat.Prime 28517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7129, 1)]) (.cons p2 (.cons p7129 .nil)) (by decide +kernel)
private theorem p1167314879 : Nat.Prime 1167314879 :=
  certified_prime (a:=11) (f:=[(2, 1), (97, 1), (211, 1), (28517, 1)]) (.cons p2 (.cons p97 (.cons p211 (.cons p28517 .nil)))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p22448389 : Nat.Prime 22448389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (787, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p787 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p1167316229 : Nat.Prime 1167316229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (22448389, 1)]) (.cons p2 (.cons p13 (.cons p22448389 .nil))) (by decide +kernel)
private theorem row8540 : Covered 8540 8541 :=
  one (certified_pair (j:=8540) (d:=675) p1167314879 p1167316229 (by decide +kernel))
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p1167588853 : Nat.Prime 1167588853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (131, 1), (15803, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p131 (.cons p15803 .nil))))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p14519 : Nat.Prime 14519 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1167588943 : Nat.Prime 1167588943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1031, 1), (14519, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1031 (.cons p14519 .nil))))) (by decide +kernel)
private theorem row8541 : Covered 8541 8542 :=
  one (certified_pair (j:=8541) (d:=45) p1167588853 p1167588943 (by decide +kernel))
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p1167862247 : Nat.Prime 1167862247 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (4447, 1), (6911, 1)]) (.cons p2 (.cons p19 (.cons p4447 (.cons p6911 .nil)))) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p1167862301 : Nat.Prime 1167862301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (193, 1), (5501, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p193 (.cons p5501 .nil))))) (by decide +kernel)
private theorem row8542 : Covered 8542 8543 :=
  one (certified_pair (j:=8542) (d:=27) p1167862247 p1167862301 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p13274269 : Nat.Prime 13274269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (4271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p4271 .nil))))) (by decide +kernel)
private theorem p1168135673 : Nat.Prime 1168135673 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13274269, 1)]) (.cons p2 (.cons p11 (.cons p13274269 .nil))) (by decide +kernel)
private theorem p1979891 : Nat.Prime 1979891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (41, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p439 .nil))))) (by decide +kernel)
private theorem p1168135691 : Nat.Prime 1168135691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (1979891, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1979891 .nil)))) (by decide +kernel)
private theorem row8543 : Covered 8543 8544 :=
  one (certified_pair (j:=8543) (d:=9) p1168135673 p1168135691 (by decide +kernel))
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1168408777 : Nat.Prime 1168408777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (163, 1), (17569, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p163 (.cons p17569 .nil))))) (by decide +kernel)
private theorem p13577 : Nat.Prime 13577 :=
  certified_prime (a:=3) (f:=[(2, 3), (1697, 1)]) (.cons p2 (.cons p1697 .nil)) (by decide +kernel)
private theorem p1168409467 : Nat.Prime 1168409467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (683, 1), (13577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p683 (.cons p13577 .nil))))) (by decide +kernel)
private theorem row8544 : Covered 8544 8545 :=
  one (certified_pair (j:=8544) (d:=345) p1168408777 p1168409467 (by decide +kernel))
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1168682531 : Nat.Prime 1168682531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (313, 1), (6121, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p313 (.cons p6121 .nil))))) (by decide +kernel)
private theorem p396971 : Nat.Prime 396971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (53, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p107 .nil))))) (by decide +kernel)
private theorem p36521333 : Nat.Prime 36521333 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (396971, 1)]) (.cons p2 (.cons p23 (.cons p396971 .nil))) (by decide +kernel)
private theorem p1168682657 : Nat.Prime 1168682657 :=
  certified_prime (a:=3) (f:=[(2, 5), (36521333, 1)]) (.cons p2 (.cons p36521333 .nil)) (by decide +kernel)
private theorem row8545 : Covered 8545 8546 :=
  one (certified_pair (j:=8545) (d:=63) p1168682531 p1168682657 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p531827 : Nat.Prime 531827 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (4507, 1)]) (.cons p2 (.cons p59 (.cons p4507 .nil))) (by decide +kernel)
private theorem p1168955747 : Nat.Prime 1168955747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (157, 1), (531827, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p531827 .nil)))) (by decide +kernel)
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p1168956449 : Nat.Prime 1168956449 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (17, 2), (11491, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p11491 .nil)))) (by decide +kernel)
private theorem row8546 : Covered 8546 8547 :=
  one (certified_pair (j:=8546) (d:=351) p1168955747 p1168956449 (by decide +kernel))
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p1169229331 : Nat.Prime 1169229331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (227, 1), (6359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 (.cons p6359 .nil))))) (by decide +kernel)
private theorem p1169229937 : Nat.Prime 1169229937 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (1297, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1297 (.cons p2683 .nil))))) (by decide +kernel)
private theorem row8547 : Covered 8547 8548 :=
  one (certified_pair (j:=8547) (d:=303) p1169229331 p1169229937 (by decide +kernel))
private theorem p22490443 : Nat.Prime 22490443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (223, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p223 (.cons p431 .nil))))) (by decide +kernel)
private theorem p1169503037 : Nat.Prime 1169503037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (22490443, 1)]) (.cons p2 (.cons p13 (.cons p22490443 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p65843 : Nat.Prime 65843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4703, 1)]) (.cons p2 (.cons p7 (.cons p4703 .nil))) (by decide +kernel)
private theorem p1169503367 : Nat.Prime 1169503367 :=
  certified_prime (a:=7) (f:=[(2, 1), (83, 1), (107, 1), (65843, 1)]) (.cons p2 (.cons p83 (.cons p107 (.cons p65843 .nil)))) (by decide +kernel)
private theorem row8548 : Covered 8548 8549 :=
  one (certified_pair (j:=8548) (d:=165) p1169503037 p1169503367 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1169776403 : Nat.Prime 1169776403 :=
  certified_prime (a:=2) (f:=[(2, 1), (659, 1), (739, 1), (1201, 1)]) (.cons p2 (.cons p659 (.cons p739 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p79039 : Nat.Prime 79039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (4391, 1)]) (.cons p2 (.cons p3 (.cons p4391 .nil))) (by decide +kernel)
private theorem p1169777201 : Nat.Prime 1169777201 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 2), (37, 1), (79039, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p79039 .nil)))) (by decide +kernel)
private theorem row8549 : Covered 8549 8550 :=
  one (certified_pair (j:=8549) (d:=399) p1169776403 p1169777201 (by decide +kernel))
private theorem p111497 : Nat.Prime 111497 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p1170049519 : Nat.Prime 1170049519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (53, 1), (111497, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p111497 .nil))))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p97504279 : Nat.Prime 97504279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (3821, 1), (4253, 1)]) (.cons p2 (.cons p3 (.cons p3821 (.cons p4253 .nil)))) (by decide +kernel)
private theorem p1170051349 : Nat.Prime 1170051349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97504279, 1)]) (.cons p2 (.cons p3 (.cons p97504279 .nil))) (by decide +kernel)
private theorem row8550 : Covered 8550 8551 :=
  one (certified_pair (j:=8550) (d:=915) p1170049519 p1170051349 (by decide +kernel))
private theorem p207799 : Nat.Prime 207799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p587 .nil)))) (by decide +kernel)
private theorem p1170323969 : Nat.Prime 1170323969 :=
  certified_prime (a:=3) (f:=[(2, 9), (11, 1), (207799, 1)]) (.cons p2 (.cons p11 (.cons p207799 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p96737 : Nat.Prime 96737 :=
  certified_prime (a:=3) (f:=[(2, 5), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p1170324227 : Nat.Prime 1170324227 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (263, 1), (96737, 1)]) (.cons p2 (.cons p23 (.cons p263 (.cons p96737 .nil)))) (by decide +kernel)
private theorem row8551 : Covered 8551 8552 :=
  one (certified_pair (j:=8551) (d:=129) p1170323969 p1170324227 (by decide +kernel))
private theorem p3463307 : Nat.Prime 3463307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (43, 1), (523, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p523 .nil))))) (by decide +kernel)
private theorem p1170597767 : Nat.Prime 1170597767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (3463307, 1)]) (.cons p2 (.cons p13 (.cons p3463307 .nil))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p269723 : Nat.Prime 269723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (7933, 1)]) (.cons p2 (.cons p17 (.cons p7933 .nil))) (by decide +kernel)
private theorem p1170597821 : Nat.Prime 1170597821 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (269723, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p269723 .nil))))) (by decide +kernel)
private theorem row8552 : Covered 8552 8553 :=
  one (certified_pair (j:=8552) (d:=27) p1170597767 p1170597821 (by decide +kernel))
private theorem p1170871453 : Nat.Prime 1170871453 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 2), (103, 1), (337, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p337 (.cons p937 .nil))))) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5575579 : Nat.Prime 5575579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (5701, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p5701 .nil)))) (by decide +kernel)
private theorem p1170871591 : Nat.Prime 1170871591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (5575579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5575579 .nil))))) (by decide +kernel)
private theorem row8553 : Covered 8553 8554 :=
  one (certified_pair (j:=8553) (d:=69) p1170871453 p1170871591 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p585572621 : Nat.Prime 585572621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (131, 1), (4217, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p131 (.cons p4217 .nil))))) (by decide +kernel)
private theorem p1171145243 : Nat.Prime 1171145243 :=
  certified_prime (a:=2) (f:=[(2, 1), (585572621, 1)]) (.cons p2 (.cons p585572621 .nil)) (by decide +kernel)
private theorem p714113 : Nat.Prime 714113 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (797, 1)]) (.cons p2 (.cons p7 (.cons p797 .nil))) (by decide +kernel)
private theorem p1171145321 : Nat.Prime 1171145321 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (41, 1), (714113, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p714113 .nil)))) (by decide +kernel)
private theorem row8554 : Covered 8554 8555 :=
  one (certified_pair (j:=8554) (d:=39) p1171145243 p1171145321 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p1439089 : Nat.Prime 1439089 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (7, 1), (4283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4283 .nil)))) (by decide +kernel)
private theorem p1171418447 : Nat.Prime 1171418447 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (1439089, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1439089 .nil)))) (by decide +kernel)
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1064927 : Nat.Prime 1064927 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (11329, 1)]) (.cons p2 (.cons p47 (.cons p11329 .nil))) (by decide +kernel)
private theorem p1171419701 : Nat.Prime 1171419701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (1064927, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1064927 .nil)))) (by decide +kernel)
private theorem row8555 : Covered 8555 8556 :=
  one (certified_pair (j:=8555) (d:=627) p1171418447 p1171419701 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p52879 : Nat.Prime 52879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p1171692883 : Nat.Prime 1171692883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1231, 1), (52879, 1)]) (.cons p2 (.cons p3 (.cons p1231 (.cons p52879 .nil)))) (by decide +kernel)
private theorem p1171692913 : Nat.Prime 1171692913 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (19, 1), (37, 1), (2671, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p37 (.cons p2671 .nil)))))) (by decide +kernel)
private theorem row8556 : Covered 8556 8557 :=
  one (certified_pair (j:=8556) (d:=15) p1171692883 p1171692913 (by decide +kernel))
private theorem p9923 : Nat.Prime 9923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (41, 1)]) (.cons p2 (.cons p11 (.cons p41 .nil))) (by decide +kernel)
private theorem p59539 : Nat.Prime 59539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9923, 1)]) (.cons p2 (.cons p3 (.cons p9923 .nil))) (by decide +kernel)
private theorem p1171965677 : Nat.Prime 1171965677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (37, 1), (59539, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p59539 .nil))))) (by decide +kernel)
private theorem p13121 : Nat.Prime 13121 :=
  certified_prime (a:=7) (f:=[(2, 6), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p10654253 : Nat.Prime 10654253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (13121, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p13121 .nil)))) (by decide +kernel)
private theorem p1171967831 : Nat.Prime 1171967831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (10654253, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p10654253 .nil)))) (by decide +kernel)
private theorem row8557 : Covered 8557 8558 :=
  one (certified_pair (j:=8557) (d:=1077) p1171965677 p1171967831 (by decide +kernel))
private theorem p1172240483 : Nat.Prime 1172240483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (151, 1), (311, 1), (1783, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p311 (.cons p1783 .nil))))) (by decide +kernel)
private theorem p1465301 : Nat.Prime 1465301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (14653, 1)]) (.cons p2 (.cons p5 (.cons p14653 .nil))) (by decide +kernel)
private theorem p1172240801 : Nat.Prime 1172240801 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (1465301, 1)]) (.cons p2 (.cons p5 (.cons p1465301 .nil))) (by decide +kernel)
private theorem row8558 : Covered 8558 8559 :=
  one (certified_pair (j:=8558) (d:=159) p1172240483 p1172240801 (by decide +kernel))
private theorem p1172513893 : Nat.Prime 1172513893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (79, 1), (229, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p229 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p542831 : Nat.Prime 542831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2857 .nil)))) (by decide +kernel)
private theorem p4342649 : Nat.Prime 4342649 :=
  certified_prime (a:=3) (f:=[(2, 3), (542831, 1)]) (.cons p2 (.cons p542831 .nil)) (by decide +kernel)
private theorem p1172515231 : Nat.Prime 1172515231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (4342649, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4342649 .nil)))) (by decide +kernel)
private theorem row8559 : Covered 8559 8560 :=
  one (certified_pair (j:=8559) (d:=669) p1172513893 p1172515231 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p545483 : Nat.Prime 545483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (829, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p829 .nil)))) (by decide +kernel)
private theorem p1172788451 : Nat.Prime 1172788451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (43, 1), (545483, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p545483 .nil)))) (by decide +kernel)
private theorem p8563 : Nat.Prime 8563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p1427 .nil))) (by decide +kernel)
private theorem p18324821 : Nat.Prime 18324821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1), (8563, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p8563 .nil)))) (by decide +kernel)
private theorem p36649643 : Nat.Prime 36649643 :=
  certified_prime (a:=2) (f:=[(2, 1), (18324821, 1)]) (.cons p2 (.cons p18324821 .nil)) (by decide +kernel)
private theorem p1172788577 : Nat.Prime 1172788577 :=
  certified_prime (a:=3) (f:=[(2, 5), (36649643, 1)]) (.cons p2 (.cons p36649643 .nil)) (by decide +kernel)
private theorem row8560 : Covered 8560 8561 :=
  one (certified_pair (j:=8560) (d:=63) p1172788451 p1172788577 (by decide +kernel))
private theorem p49363 : Nat.Prime 49363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p433 .nil)))) (by decide +kernel)
private theorem p1173062333 : Nat.Prime 1173062333 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (457, 1), (49363, 1)]) (.cons p2 (.cons p13 (.cons p457 (.cons p49363 .nil)))) (by decide +kernel)
private theorem p584777 : Nat.Prime 584777 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (1091, 1)]) (.cons p2 (.cons p67 (.cons p1091 .nil))) (by decide +kernel)
private theorem p1173062663 : Nat.Prime 1173062663 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (59, 1), (584777, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p584777 .nil)))) (by decide +kernel)
private theorem row8561 : Covered 8561 8562 :=
  one (certified_pair (j:=8561) (d:=165) p1173062333 p1173062663 (by decide +kernel))
private theorem p1173336121 : Nat.Prime 1173336121 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (181, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p181 (.cons p1637 .nil)))))) (by decide +kernel)
private theorem p86491 : Nat.Prime 86491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1173336907 : Nat.Prime 1173336907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 1), (86491, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 (.cons p86491 .nil)))))) (by decide +kernel)
private theorem row8562 : Covered 8562 8563 :=
  one (certified_pair (j:=8562) (d:=393) p1173336121 p1173336907 (by decide +kernel))
private theorem p2497043 : Nat.Prime 2497043 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (23557, 1)]) (.cons p2 (.cons p53 (.cons p23557 .nil))) (by decide +kernel)
private theorem p1173610211 : Nat.Prime 1173610211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (2497043, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p2497043 .nil)))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1173610913 : Nat.Prime 1173610913 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (1021, 1), (2113, 1)]) (.cons p2 (.cons p17 (.cons p1021 (.cons p2113 .nil)))) (by decide +kernel)
private theorem row8563 : Covered 8563 8564 :=
  one (certified_pair (j:=8563) (d:=351) p1173610211 p1173610913 (by decide +kernel))
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1173884501 : Nat.Prime 1173884501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (137, 1), (17137, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p17137 .nil)))) (by decide +kernel)
private theorem p25037 : Nat.Prime 25037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (569, 1)]) (.cons p2 (.cons p11 (.cons p569 .nil))) (by decide +kernel)
private theorem p1173884783 : Nat.Prime 1173884783 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (17, 1), (197, 1), (25037, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p197 (.cons p25037 .nil))))) (by decide +kernel)
private theorem row8564 : Covered 8564 8565 :=
  one (certified_pair (j:=8564) (d:=141) p1173884501 p1173884783 (by decide +kernel))
private theorem p1174158721 : Nat.Prime 1174158721 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 3), (5, 1), (7, 1), (17, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p571 .nil)))))) (by decide +kernel)
private theorem p1174158787 : Nat.Prime 1174158787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 2), (67, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p67 (.cons p151 .nil)))))) (by decide +kernel)
private theorem row8565 : Covered 8565 8566 :=
  one (certified_pair (j:=8565) (d:=33) p1174158721 p1174158787 (by decide +kernel))
private theorem p416761 : Nat.Prime 416761 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p151 .nil))))) (by decide +kernel)
private theorem p1174432499 : Nat.Prime 1174432499 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1), (416761, 1)]) (.cons p2 (.cons p1409 (.cons p416761 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p73402081 : Nat.Prime 73402081 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p4133 .nil))))) (by decide +kernel)
private theorem p1174433297 : Nat.Prime 1174433297 :=
  certified_prime (a:=3) (f:=[(2, 4), (73402081, 1)]) (.cons p2 (.cons p73402081 .nil)) (by decide +kernel)
private theorem row8566 : Covered 8566 8567 :=
  one (certified_pair (j:=8566) (d:=399) p1174432499 p1174433297 (by decide +kernel))
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p1174707071 : Nat.Prime 1174707071 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (71, 1), (139, 1), (11903, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p139 (.cons p11903 .nil))))) (by decide +kernel)
private theorem p1174707077 : Nat.Prime 1174707077 :=
  certified_prime (a:=2) (f:=[(2, 2), (17137, 2)]) (.cons p2 (.cons p17137 .nil)) (by decide +kernel)
private theorem row8567 : Covered 8567 8568 :=
  one (certified_pair (j:=8567) (d:=3) p1174707071 p1174707077 (by decide +kernel))
private theorem p1350553 : Nat.Prime 1350553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (8039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8039 .nil)))) (by decide +kernel)
private theorem p1174981111 : Nat.Prime 1174981111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (1350553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1350553 .nil))))) (by decide +kernel)
private theorem p5759713 : Nat.Prime 5759713 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (2857, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2857 .nil)))) (by decide +kernel)
private theorem p1174981453 : Nat.Prime 1174981453 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (17, 1), (5759713, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5759713 .nil)))) (by decide +kernel)
private theorem row8568 : Covered 8568 8569 :=
  one (certified_pair (j:=8568) (d:=171) p1174981111 p1174981453 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p4738933 : Nat.Prime 4738933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3989 .nil)))) (by decide +kernel)
private theorem p587627693 : Nat.Prime 587627693 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (4738933, 1)]) (.cons p2 (.cons p31 (.cons p4738933 .nil))) (by decide +kernel)
private theorem p1175255387 : Nat.Prime 1175255387 :=
  certified_prime (a:=2) (f:=[(2, 1), (587627693, 1)]) (.cons p2 (.cons p587627693 .nil)) (by decide +kernel)
private theorem p9949 : Nat.Prime 9949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p6387259 : Nat.Prime 6387259 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (107, 1), (9949, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p9949 .nil)))) (by decide +kernel)
private theorem p1175255657 : Nat.Prime 1175255657 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (6387259, 1)]) (.cons p2 (.cons p23 (.cons p6387259 .nil))) (by decide +kernel)
private theorem row8569 : Covered 8569 8570 :=
  one (certified_pair (j:=8569) (d:=135) p1175255387 p1175255657 (by decide +kernel))
private theorem p34961 : Nat.Prime 34961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1258597 : Nat.Prime 1258597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (34961, 1)]) (.cons p2 (.cons p3 (.cons p34961 .nil))) (by decide +kernel)
private theorem p1175529599 : Nat.Prime 1175529599 :=
  certified_prime (a:=19) (f:=[(2, 1), (467, 1), (1258597, 1)]) (.cons p2 (.cons p467 (.cons p1258597 .nil))) (by decide +kernel)
private theorem p765319 : Nat.Prime 765319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (229, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p557 .nil)))) (by decide +kernel)
private theorem p293882497 : Nat.Prime 293882497 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (765319, 1)]) (.cons p2 (.cons p3 (.cons p765319 .nil))) (by decide +kernel)
private theorem p1175529989 : Nat.Prime 1175529989 :=
  certified_prime (a:=2) (f:=[(2, 2), (293882497, 1)]) (.cons p2 (.cons p293882497 .nil)) (by decide +kernel)
private theorem row8570 : Covered 8570 8571 :=
  one (certified_pair (j:=8570) (d:=195) p1175529599 p1175529989 (by decide +kernel))
private theorem p1175803987 : Nat.Prime 1175803987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (661, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p661 (.cons p1033 .nil)))))) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1175804209 : Nat.Prime 1175804209 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (19, 1), (31, 1), (4621, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p4621 .nil))))) (by decide +kernel)
private theorem row8571 : Covered 8571 8572 :=
  one (certified_pair (j:=8571) (d:=111) p1175803987 p1175804209 (by decide +kernel))
private theorem p41687 : Nat.Prime 41687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1097, 1)]) (.cons p2 (.cons p19 (.cons p1097 .nil))) (by decide +kernel)
private theorem p250123 : Nat.Prime 250123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41687, 1)]) (.cons p2 (.cons p3 (.cons p41687 .nil))) (by decide +kernel)
private theorem p1176078347 : Nat.Prime 1176078347 :=
  certified_prime (a:=2) (f:=[(2, 1), (2351, 1), (250123, 1)]) (.cons p2 (.cons p2351 (.cons p250123 .nil))) (by decide +kernel)
private theorem p46229 : Nat.Prime 46229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p92459 : Nat.Prime 92459 :=
  certified_prime (a:=2) (f:=[(2, 1), (46229, 1)]) (.cons p2 (.cons p46229 .nil)) (by decide +kernel)
private theorem p29401963 : Nat.Prime 29401963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (92459, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p92459 .nil)))) (by decide +kernel)
private theorem p1176078521 : Nat.Prime 1176078521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29401963, 1)]) (.cons p2 (.cons p5 (.cons p29401963 .nil))) (by decide +kernel)
private theorem row8572 : Covered 8572 8573 :=
  one (certified_pair (j:=8572) (d:=87) p1176078347 p1176078521 (by decide +kernel))
private theorem p5347051 : Nat.Prime 5347051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (43, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p829 .nil))))) (by decide +kernel)
private theorem p1176351221 : Nat.Prime 1176351221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (5347051, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5347051 .nil)))) (by decide +kernel)
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p46889 : Nat.Prime 46889 :=
  certified_prime (a:=3) (f:=[(2, 3), (5861, 1)]) (.cons p2 (.cons p5861 .nil)) (by decide +kernel)
private theorem p375113 : Nat.Prime 375113 :=
  certified_prime (a:=3) (f:=[(2, 3), (46889, 1)]) (.cons p2 (.cons p46889 .nil)) (by decide +kernel)
private theorem p84025313 : Nat.Prime 84025313 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (375113, 1)]) (.cons p2 (.cons p7 (.cons p375113 .nil))) (by decide +kernel)
private theorem p1176354383 : Nat.Prime 1176354383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (84025313, 1)]) (.cons p2 (.cons p7 (.cons p84025313 .nil))) (by decide +kernel)
private theorem row8573 : Covered 8573 8574 :=
  one (certified_pair (j:=8573) (d:=1581) p1176351221 p1176354383 (by decide +kernel))
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p10607 : Nat.Prime 10607 :=
  certified_prime (a:=5) (f:=[(2, 1), (5303, 1)]) (.cons p2 (.cons p5303 .nil)) (by decide +kernel)
private theorem p84857 : Nat.Prime 84857 :=
  certified_prime (a:=3) (f:=[(2, 3), (10607, 1)]) (.cons p2 (.cons p10607 .nil)) (by decide +kernel)
private theorem p1176627163 : Nat.Prime 1176627163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2311, 1), (84857, 1)]) (.cons p2 (.cons p3 (.cons p2311 (.cons p84857 .nil)))) (by decide +kernel)
private theorem p23857 : Nat.Prime 23857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1176627241 : Nat.Prime 1176627241 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (137, 1), (23857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p23857 .nil))))) (by decide +kernel)
private theorem row8574 : Covered 8574 8575 :=
  one (certified_pair (j:=8574) (d:=39) p1176627163 p1176627241 (by decide +kernel))
private theorem p6733 : Nat.Prime 6733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1176901469 : Nat.Prime 1176901469 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (491, 1), (6733, 1)]) (.cons p2 (.cons p89 (.cons p491 (.cons p6733 .nil)))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p134873 : Nat.Prime 134873 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (733, 1)]) (.cons p2 (.cons p23 (.cons p733 .nil))) (by decide +kernel)
private theorem p1176901799 : Nat.Prime 1176901799 :=
  certified_prime (a:=13) (f:=[(2, 1), (4363, 1), (134873, 1)]) (.cons p2 (.cons p4363 (.cons p134873 .nil))) (by decide +kernel)
private theorem row8575 : Covered 8575 8576 :=
  one (certified_pair (j:=8575) (d:=165) p1176901469 p1176901799 (by decide +kernel))
private theorem p76163 : Nat.Prime 76163 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (337, 1)]) (.cons p2 (.cons p113 (.cons p337 .nil))) (by decide +kernel)
private theorem p42041977 : Nat.Prime 42041977 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (76163, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p76163 .nil)))) (by decide +kernel)
private theorem p1177175357 : Nat.Prime 1177175357 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (42041977, 1)]) (.cons p2 (.cons p7 (.cons p42041977 .nil))) (by decide +kernel)
private theorem p743167 : Nat.Prime 743167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4459003 : Nat.Prime 4459003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (743167, 1)]) (.cons p2 (.cons p3 (.cons p743167 .nil))) (by decide +kernel)
private theorem p26754019 : Nat.Prime 26754019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4459003, 1)]) (.cons p2 (.cons p3 (.cons p4459003 .nil))) (by decide +kernel)
private theorem p588588419 : Nat.Prime 588588419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (26754019, 1)]) (.cons p2 (.cons p11 (.cons p26754019 .nil))) (by decide +kernel)
private theorem p1177176839 : Nat.Prime 1177176839 :=
  certified_prime (a:=11) (f:=[(2, 1), (588588419, 1)]) (.cons p2 (.cons p588588419 .nil)) (by decide +kernel)
private theorem row8576 : Covered 8576 8577 :=
  one (certified_pair (j:=8576) (d:=741) p1177175357 p1177176839 (by decide +kernel))
private theorem p34129 : Nat.Prime 34129 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p39248351 : Nat.Prime 39248351 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (23, 1), (34129, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p34129 .nil)))) (by decide +kernel)
private theorem p1177450531 : Nat.Prime 1177450531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (39248351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p39248351 .nil)))) (by decide +kernel)
private theorem p12265111 : Nat.Prime 12265111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (13, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p1177450657 : Nat.Prime 1177450657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (12265111, 1)]) (.cons p2 (.cons p3 (.cons p12265111 .nil))) (by decide +kernel)
private theorem row8577 : Covered 8577 8578 :=
  one (certified_pair (j:=8577) (d:=63) p1177450531 p1177450657 (by decide +kernel))
private theorem p370121 : Nat.Prime 370121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p487 .nil)))) (by decide +kernel)
private theorem p1177725023 : Nat.Prime 1177725023 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (43, 1), (370121, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p370121 .nil)))) (by decide +kernel)
private theorem p28711 : Nat.Prime 28711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1177725221 : Nat.Prime 1177725221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (293, 1), (28711, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p293 (.cons p28711 .nil))))) (by decide +kernel)
private theorem row8578 : Covered 8578 8579 :=
  one (certified_pair (j:=8578) (d:=99) p1177725023 p1177725221 (by decide +kernel))
private theorem p118273 : Nat.Prime 118273 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p117799909 : Nat.Prime 117799909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (118273, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p118273 .nil)))) (by decide +kernel)
private theorem p1177999091 : Nat.Prime 1177999091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (117799909, 1)]) (.cons p2 (.cons p5 (.cons p117799909 .nil))) (by decide +kernel)
private theorem p3067709 : Nat.Prime 3067709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (331, 2)]) (.cons p2 (.cons p7 (.cons p331 .nil))) (by decide +kernel)
private theorem p73625017 : Nat.Prime 73625017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3067709, 1)]) (.cons p2 (.cons p3 (.cons p3067709 .nil))) (by decide +kernel)
private theorem p1178000273 : Nat.Prime 1178000273 :=
  certified_prime (a:=3) (f:=[(2, 4), (73625017, 1)]) (.cons p2 (.cons p73625017 .nil)) (by decide +kernel)
private theorem row8579 : Covered 8579 8580 :=
  one (certified_pair (j:=8579) (d:=591) p1177999091 p1178000273 (by decide +kernel))
private theorem p696379 : Nat.Prime 696379 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (277, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p419 .nil)))) (by decide +kernel)
private theorem p1178273269 : Nat.Prime 1178273269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (696379, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p696379 .nil)))) (by decide +kernel)
private theorem p12517 : Nat.Prime 12517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1178275279 : Nat.Prime 1178275279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (541, 1), (12517, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p541 (.cons p12517 .nil))))) (by decide +kernel)
private theorem row8580 : Covered 8580 8581 :=
  one (certified_pair (j:=8580) (d:=1005) p1178273269 p1178275279 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p84182057 : Nat.Prime 84182057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (821, 1), (1831, 1)]) (.cons p2 (.cons p7 (.cons p821 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p1178548799 : Nat.Prime 1178548799 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 1), (84182057, 1)]) (.cons p2 (.cons p7 (.cons p84182057 .nil))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p176747 : Nat.Prime 176747 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (1319, 1)]) (.cons p2 (.cons p67 (.cons p1319 .nil))) (by decide +kernel)
private theorem p1178548997 : Nat.Prime 1178548997 :=
  certified_prime (a:=2) (f:=[(2, 2), (1667, 1), (176747, 1)]) (.cons p2 (.cons p1667 (.cons p176747 .nil))) (by decide +kernel)
private theorem row8581 : Covered 8581 8582 :=
  one (certified_pair (j:=8581) (d:=99) p1178548799 p1178548997 (by decide +kernel))
private theorem p46301 : Nat.Prime 46301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (463, 1)]) (.cons p2 (.cons p5 (.cons p463 .nil))) (by decide +kernel)
private theorem p1178823461 : Nat.Prime 1178823461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (67, 1), (46301, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 (.cons p46301 .nil))))) (by decide +kernel)
private theorem p25601 : Nat.Prime 25601 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1178823647 : Nat.Prime 1178823647 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (23, 1), (25601, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p23 (.cons p25601 .nil)))))) (by decide +kernel)
private theorem row8582 : Covered 8582 8583 :=
  one (certified_pair (j:=8582) (d:=93) p1178823461 p1178823647 (by decide +kernel))
private theorem p3779161 : Nat.Prime 3779161 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p409 .nil)))))) (by decide +kernel)
private theorem p1179098233 : Nat.Prime 1179098233 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (3779161, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3779161 .nil)))) (by decide +kernel)
private theorem p1179098251 : Nat.Prime 1179098251 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 3), (11, 1), (131, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p131 (.cons p1091 .nil)))))) (by decide +kernel)
private theorem row8583 : Covered 8583 8584 :=
  one (certified_pair (j:=8583) (d:=9) p1179098233 p1179098251 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p17343719 : Nat.Prime 17343719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (719, 1), (1723, 1)]) (.cons p2 (.cons p7 (.cons p719 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p1179372893 : Nat.Prime 1179372893 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (17343719, 1)]) (.cons p2 (.cons p17 (.cons p17343719 .nil))) (by decide +kernel)
private theorem p39563 : Nat.Prime 39563 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (151, 1)]) (.cons p2 (.cons p131 (.cons p151 .nil))) (by decide +kernel)
private theorem p1179373031 : Nat.Prime 1179373031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (271, 1), (39563, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p271 (.cons p39563 .nil))))) (by decide +kernel)
private theorem row8584 : Covered 8584 8585 :=
  one (certified_pair (j:=8584) (d:=69) p1179372893 p1179373031 (by decide +kernel))
private theorem p1179647597 : Nat.Prime 1179647597 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (947, 1), (1303, 1)]) (.cons p2 (.cons p239 (.cons p947 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p28201 : Nat.Prime 28201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1179647831 : Nat.Prime 1179647831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (47, 1), (89, 1), (28201, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p89 (.cons p28201 .nil))))) (by decide +kernel)
private theorem row8585 : Covered 8585 8586 :=
  one (certified_pair (j:=8585) (d:=117) p1179647597 p1179647831 (by decide +kernel))
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1179922033 : Nat.Prime 1179922033 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (641, 1), (4261, 1)]) (.cons p2 (.cons p3 (.cons p641 (.cons p4261 .nil)))) (by decide +kernel)
private theorem p98326913 : Nat.Prime 98326913 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (73, 1), (619, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p619 .nil)))) (by decide +kernel)
private theorem p196653827 : Nat.Prime 196653827 :=
  certified_prime (a:=2) (f:=[(2, 1), (98326913, 1)]) (.cons p2 (.cons p98326913 .nil)) (by decide +kernel)
private theorem p1179922963 : Nat.Prime 1179922963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (196653827, 1)]) (.cons p2 (.cons p3 (.cons p196653827 .nil))) (by decide +kernel)
private theorem row8586 : Covered 8586 8587 :=
  one (certified_pair (j:=8586) (d:=465) p1179922033 p1179922963 (by decide +kernel))
private theorem p20323 : Nat.Prime 20323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1129 .nil))) (by decide +kernel)
private theorem p1180197257 : Nat.Prime 1180197257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (61, 1), (20323, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 (.cons p20323 .nil))))) (by decide +kernel)
private theorem p10729067 : Nat.Prime 10729067 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (157, 1), (727, 1)]) (.cons p2 (.cons p47 (.cons p157 (.cons p727 .nil)))) (by decide +kernel)
private theorem p1180197371 : Nat.Prime 1180197371 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (10729067, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p10729067 .nil)))) (by decide +kernel)
private theorem row8587 : Covered 8587 8588 :=
  one (certified_pair (j:=8587) (d:=57) p1180197257 p1180197371 (by decide +kernel))
private theorem p79697 : Nat.Prime 79697 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (293, 1)]) (.cons p2 (.cons p17 (.cons p293 .nil))) (by decide +kernel)
private theorem p590235983 : Nat.Prime 590235983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 2), (79697, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p79697 .nil)))) (by decide +kernel)
private theorem p1180471967 : Nat.Prime 1180471967 :=
  certified_prime (a:=5) (f:=[(2, 1), (590235983, 1)]) (.cons p2 (.cons p590235983 .nil)) (by decide +kernel)
private theorem p61637 : Nat.Prime 61637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (811, 1)]) (.cons p2 (.cons p19 (.cons p811 .nil))) (by decide +kernel)
private theorem p2218933 : Nat.Prime 2218933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (61637, 1)]) (.cons p2 (.cons p3 (.cons p61637 .nil))) (by decide +kernel)
private theorem p1180472357 : Nat.Prime 1180472357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (2218933, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2218933 .nil)))) (by decide +kernel)
private theorem row8588 : Covered 8588 8589 :=
  one (certified_pair (j:=8588) (d:=195) p1180471967 p1180472357 (by decide +kernel))
private theorem p3514127 : Nat.Prime 3514127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p1201 .nil))))) (by decide +kernel)
private theorem p1180746673 : Nat.Prime 1180746673 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (3514127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3514127 .nil)))) (by decide +kernel)
private theorem p1180747411 : Nat.Prime 1180747411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (359, 1), (6449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p359 (.cons p6449 .nil)))))) (by decide +kernel)
private theorem row8589 : Covered 8589 8590 :=
  one (certified_pair (j:=8589) (d:=369) p1180746673 p1180747411 (by decide +kernel))
private theorem p843587 : Nat.Prime 843587 :=
  certified_prime (a:=2) (f:=[(2, 1), (463, 1), (911, 1)]) (.cons p2 (.cons p463 (.cons p911 .nil))) (by decide +kernel)
private theorem p1181021801 : Nat.Prime 1181021801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (843587, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p843587 .nil)))) (by decide +kernel)
private theorem p646781 : Nat.Prime 646781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p443 .nil)))) (by decide +kernel)
private theorem p1181022107 : Nat.Prime 1181022107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (83, 1), (646781, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p646781 .nil)))) (by decide +kernel)
private theorem row8590 : Covered 8590 8591 :=
  one (certified_pair (j:=8590) (d:=153) p1181021801 p1181022107 (by decide +kernel))
private theorem p115361 : Nat.Prime 115361 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p9228881 : Nat.Prime 9228881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (115361, 1)]) (.cons p2 (.cons p5 (.cons p115361 .nil))) (by decide +kernel)
private theorem p1181296769 : Nat.Prime 1181296769 :=
  certified_prime (a:=3) (f:=[(2, 7), (9228881, 1)]) (.cons p2 (.cons p9228881 .nil)) (by decide +kernel)
private theorem p3245321 : Nat.Prime 3245321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (79, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6490643 : Nat.Prime 6490643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3245321, 1)]) (.cons p2 (.cons p3245321 .nil)) (by decide +kernel)
private theorem p1181297027 : Nat.Prime 1181297027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (6490643, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p6490643 .nil)))) (by decide +kernel)
private theorem row8591 : Covered 8591 8592 :=
  one (certified_pair (j:=8591) (d:=129) p1181296769 p1181297027 (by decide +kernel))
private theorem p525143 : Nat.Prime 525143 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (1889, 1)]) (.cons p2 (.cons p139 (.cons p1889 .nil))) (by decide +kernel)
private theorem p1181571751 : Nat.Prime 1181571751 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 3), (525143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p525143 .nil)))) (by decide +kernel)
private theorem p151717 : Nat.Prime 151717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p269 .nil)))) (by decide +kernel)
private theorem p1181571997 : Nat.Prime 1181571997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1), (151717, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p151717 .nil))))) (by decide +kernel)
private theorem row8592 : Covered 8592 8593 :=
  one (certified_pair (j:=8592) (d:=123) p1181571751 p1181571997 (by decide +kernel))
private theorem p9011 : Nat.Prime 9011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p32789 : Nat.Prime 32789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1171, 1)]) (.cons p2 (.cons p7 (.cons p1171 .nil))) (by decide +kernel)
private theorem p1181846717 : Nat.Prime 1181846717 :=
  certified_prime (a:=2) (f:=[(2, 2), (9011, 1), (32789, 1)]) (.cons p2 (.cons p9011 (.cons p32789 .nil))) (by decide +kernel)
private theorem p60041 : Nat.Prime 60041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p590923523 : Nat.Prime 590923523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (37, 1), (60041, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p60041 .nil))))) (by decide +kernel)
private theorem p1181847047 : Nat.Prime 1181847047 :=
  certified_prime (a:=5) (f:=[(2, 1), (590923523, 1)]) (.cons p2 (.cons p590923523 .nil)) (by decide +kernel)
private theorem row8593 : Covered 8593 8594 :=
  one (certified_pair (j:=8593) (d:=165) p1181846717 p1181847047 (by decide +kernel))
private theorem p1182121517 : Nat.Prime 1182121517 :=
  certified_prime (a:=2) (f:=[(2, 2), (5351, 1), (55229, 1)]) (.cons p2 (.cons p5351 (.cons p55229 .nil))) (by decide +kernel)
private theorem p63439 : Nat.Prime 63439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1182122327 : Nat.Prime 1182122327 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 3), (63439, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p63439 .nil)))) (by decide +kernel)
private theorem row8594 : Covered 8594 8595 :=
  one (certified_pair (j:=8594) (d:=405) p1182121517 p1182122327 (by decide +kernel))
private theorem p71143 : Nat.Prime 71143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (71, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1182396661 : Nat.Prime 1182396661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (277, 1), (71143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 (.cons p71143 .nil))))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p1182397327 : Nat.Prime 1182397327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (2389, 1), (7499, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2389 (.cons p7499 .nil))))) (by decide +kernel)
private theorem row8595 : Covered 8595 8596 :=
  one (certified_pair (j:=8595) (d:=333) p1182396661 p1182397327 (by decide +kernel))
private theorem p35291 : Nat.Prime 35291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3529, 1)]) (.cons p2 (.cons p5 (.cons p3529 .nil))) (by decide +kernel)
private theorem p1182671993 : Nat.Prime 1182671993 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (71, 1), (35291, 1)]) (.cons p2 (.cons p59 (.cons p71 (.cons p35291 .nil)))) (by decide +kernel)
private theorem p203909 : Nat.Prime 203909 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2683, 1)]) (.cons p2 (.cons p19 (.cons p2683 .nil))) (by decide +kernel)
private theorem p591336101 : Nat.Prime 591336101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (203909, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p203909 .nil)))) (by decide +kernel)
private theorem p1182672203 : Nat.Prime 1182672203 :=
  certified_prime (a:=2) (f:=[(2, 1), (591336101, 1)]) (.cons p2 (.cons p591336101 .nil)) (by decide +kernel)
private theorem row8596 : Covered 8596 8597 :=
  one (certified_pair (j:=8596) (d:=105) p1182671993 p1182672203 (by decide +kernel))
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p3840737 : Nat.Prime 3840737 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (6317, 1)]) (.cons p2 (.cons p19 (.cons p6317 .nil))) (by decide +kernel)
private theorem p1182946997 : Nat.Prime 1182946997 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (3840737, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p3840737 .nil)))) (by decide +kernel)
private theorem p657193 : Nat.Prime 657193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (139, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p197 .nil)))) (by decide +kernel)
private theorem p19715791 : Nat.Prime 19715791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (657193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p657193 .nil)))) (by decide +kernel)
private theorem p118294747 : Nat.Prime 118294747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19715791, 1)]) (.cons p2 (.cons p3 (.cons p19715791 .nil))) (by decide +kernel)
private theorem p1182947471 : Nat.Prime 1182947471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (118294747, 1)]) (.cons p2 (.cons p5 (.cons p118294747 .nil))) (by decide +kernel)
private theorem row8597 : Covered 8597 8598 :=
  one (certified_pair (j:=8597) (d:=237) p1182946997 p1182947471 (by decide +kernel))
private theorem p1439443 : Nat.Prime 1439443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (211, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p379 .nil)))) (by decide +kernel)
private theorem p1183222147 : Nat.Prime 1183222147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (1439443, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1439443 .nil)))) (by decide +kernel)
private theorem p13339 : Nat.Prime 13339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1183222657 : Nat.Prime 1183222657 :=
  certified_prime (a:=59) (f:=[(2, 7), (3, 2), (7, 1), (11, 1), (13339, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13339 .nil))))) (by decide +kernel)
private theorem row8598 : Covered 8598 8599 :=
  one (certified_pair (j:=8598) (d:=255) p1183222147 p1183222657 (by decide +kernel))
private theorem p516811 : Nat.Prime 516811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p1183497191 : Nat.Prime 1183497191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (229, 1), (516811, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p516811 .nil)))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1183498013 : Nat.Prime 1183498013 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (277, 1), (6553, 1)]) (.cons p2 (.cons p163 (.cons p277 (.cons p6553 .nil)))) (by decide +kernel)
private theorem row8599 : Covered 8599 8600 :=
  one (certified_pair (j:=8599) (d:=411) p1183497191 p1183498013 (by decide +kernel))
private theorem p291857 : Nat.Prime 291857 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1751143 : Nat.Prime 1751143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (291857, 1)]) (.cons p2 (.cons p3 (.cons p291857 .nil))) (by decide +kernel)
private theorem p1183772669 : Nat.Prime 1183772669 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (1751143, 1)]) (.cons p2 (.cons p13 (.cons p1751143 .nil))) (by decide +kernel)
private theorem p389399 : Nat.Prime 389399 :=
  certified_prime (a:=17) (f:=[(2, 1), (113, 1), (1723, 1)]) (.cons p2 (.cons p113 (.cons p1723 .nil))) (by decide +kernel)
private theorem p31151921 : Nat.Prime 31151921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (389399, 1)]) (.cons p2 (.cons p5 (.cons p389399 .nil))) (by decide +kernel)
private theorem p1183772999 : Nat.Prime 1183772999 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (31151921, 1)]) (.cons p2 (.cons p19 (.cons p31151921 .nil))) (by decide +kernel)
private theorem row8600 : Covered 8600 8601 :=
  one (certified_pair (j:=8600) (d:=165) p1183772669 p1183772999 (by decide +kernel))
private theorem p7699 : Nat.Prime 7699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p369553 : Nat.Prime 369553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7699, 1)]) (.cons p2 (.cons p3 (.cons p7699 .nil))) (by decide +kernel)
private theorem p197341303 : Nat.Prime 197341303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (369553, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p369553 .nil)))) (by decide +kernel)
private theorem p1184047819 : Nat.Prime 1184047819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (197341303, 1)]) (.cons p2 (.cons p3 (.cons p197341303 .nil))) (by decide +kernel)
private theorem p14869 : Nat.Prime 14869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7047907 : Nat.Prime 7047907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (79, 1), (14869, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p14869 .nil)))) (by decide +kernel)
private theorem p1184048377 : Nat.Prime 1184048377 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (7047907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7047907 .nil)))) (by decide +kernel)
private theorem row8601 : Covered 8601 8602 :=
  one (certified_pair (j:=8601) (d:=279) p1184047819 p1184048377 (by decide +kernel))
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p1184323247 : Nat.Prime 1184323247 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (787, 1), (7757, 1)]) (.cons p2 (.cons p97 (.cons p787 (.cons p7757 .nil)))) (by decide +kernel)
private theorem p23677 : Nat.Prime 23677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p1184323541 : Nat.Prime 1184323541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (61, 1), (23677, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p61 (.cons p23677 .nil))))) (by decide +kernel)
private theorem row8602 : Covered 8602 8603 :=
  one (certified_pair (j:=8602) (d:=147) p1184323247 p1184323541 (by decide +kernel))
private theorem p11437 : Nat.Prime 11437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p1184598713 : Nat.Prime 1184598713 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (107, 1), (11437, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p11437 .nil)))) (by decide +kernel)
private theorem p94541 : Nat.Prime 94541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1184598731 : Nat.Prime 1184598731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (179, 1), (94541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p179 (.cons p94541 .nil))))) (by decide +kernel)
private theorem row8603 : Covered 8603 8604 :=
  one (certified_pair (j:=8603) (d:=9) p1184598713 p1184598731 (by decide +kernel))
private theorem p138679 : Nat.Prime 138679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p797 .nil)))) (by decide +kernel)
private theorem p1184873377 : Nat.Prime 1184873377 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (89, 1), (138679, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p138679 .nil)))) (by decide +kernel)
private theorem p106861 : Nat.Prime 106861 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p137 .nil))))) (by decide +kernel)
private theorem p65826377 : Nat.Prime 65826377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (106861, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p106861 .nil)))) (by decide +kernel)
private theorem p1184874787 : Nat.Prime 1184874787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (65826377, 1)]) (.cons p2 (.cons p3 (.cons p65826377 .nil))) (by decide +kernel)
private theorem row8604 : Covered 8604 8605 :=
  one (certified_pair (j:=8604) (d:=705) p1184873377 p1184874787 (by decide +kernel))
private theorem p460073 : Nat.Prime 460073 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (439, 1)]) (.cons p2 (.cons p131 (.cons p439 .nil))) (by decide +kernel)
private theorem p920147 : Nat.Prime 920147 :=
  certified_prime (a:=2) (f:=[(2, 1), (460073, 1)]) (.cons p2 (.cons p460073 .nil)) (by decide +kernel)
private theorem p12882059 : Nat.Prime 12882059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (920147, 1)]) (.cons p2 (.cons p7 (.cons p920147 .nil))) (by decide +kernel)
private theorem p1185149429 : Nat.Prime 1185149429 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (12882059, 1)]) (.cons p2 (.cons p23 (.cons p12882059 .nil))) (by decide +kernel)
private theorem p821879 : Nat.Prime 821879 :=
  certified_prime (a:=7) (f:=[(2, 1), (607, 1), (677, 1)]) (.cons p2 (.cons p607 (.cons p677 .nil))) (by decide +kernel)
private theorem p1185149519 : Nat.Prime 1185149519 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (103, 1), (821879, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p821879 .nil)))) (by decide +kernel)
private theorem row8605 : Covered 8605 8606 :=
  one (certified_pair (j:=8605) (d:=45) p1185149429 p1185149519 (by decide +kernel))
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p1185424403 : Nat.Prime 1185424403 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4003, 1), (7793, 1)]) (.cons p2 (.cons p19 (.cons p4003 (.cons p7793 .nil)))) (by decide +kernel)
private theorem p13903 : Nat.Prime 13903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p1185425393 : Nat.Prime 1185425393 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 2), (13903, 1)]) (.cons p2 (.cons p73 (.cons p13903 .nil))) (by decide +kernel)
private theorem row8606 : Covered 8606 8607 :=
  one (certified_pair (j:=8606) (d:=495) p1185424403 p1185425393 (by decide +kernel))
private theorem p328813 : Nat.Prime 328813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1185699679 : Nat.Prime 1185699679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (601, 1), (328813, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p328813 .nil)))) (by decide +kernel)
private theorem p12253 : Nat.Prime 12253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p441109 : Nat.Prime 441109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (12253, 1)]) (.cons p2 (.cons p3 (.cons p12253 .nil))) (by decide +kernel)
private theorem p49404209 : Nat.Prime 49404209 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (441109, 1)]) (.cons p2 (.cons p7 (.cons p441109 .nil))) (by decide +kernel)
private theorem p98808419 : Nat.Prime 98808419 :=
  certified_prime (a:=2) (f:=[(2, 1), (49404209, 1)]) (.cons p2 (.cons p49404209 .nil)) (by decide +kernel)
private theorem p1185701029 : Nat.Prime 1185701029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (98808419, 1)]) (.cons p2 (.cons p3 (.cons p98808419 .nil))) (by decide +kernel)
private theorem row8607 : Covered 8607 8608 :=
  one (certified_pair (j:=8607) (d:=675) p1185699679 p1185701029 (by decide +kernel))
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p1185975671 : Nat.Prime 1185975671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (1447, 1), (7451, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1447 (.cons p7451 .nil))))) (by decide +kernel)
private theorem p174101 : Nat.Prime 174101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1741, 1)]) (.cons p2 (.cons p5 (.cons p1741 .nil))) (by decide +kernel)
private theorem p1185976013 : Nat.Prime 1185976013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (131, 1), (174101, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p174101 .nil)))) (by decide +kernel)
private theorem row8608 : Covered 8608 8609 :=
  one (certified_pair (j:=8608) (d:=171) p1185975671 p1185976013 (by decide +kernel))
private theorem p2481697 : Nat.Prime 2481697 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 2), (7, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p1186251167 : Nat.Prime 1186251167 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (2481697, 1)]) (.cons p2 (.cons p239 (.cons p2481697 .nil))) (by decide +kernel)
private theorem p234067 : Nat.Prime 234067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5573 .nil)))) (by decide +kernel)
private theorem p1186251557 : Nat.Prime 1186251557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (181, 1), (234067, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p234067 .nil)))) (by decide +kernel)
private theorem row8609 : Covered 8609 8610 :=
  one (certified_pair (j:=8609) (d:=195) p1186251167 p1186251557 (by decide +kernel))
private theorem p11261 : Nat.Prime 11261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p563 .nil))) (by decide +kernel)
private theorem p1186526527 : Nat.Prime 1186526527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1033, 1), (11261, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1033 (.cons p11261 .nil))))) (by decide +kernel)
private theorem p565013 : Nat.Prime 565013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (1187, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p1186527301 : Nat.Prime 1186527301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (565013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p565013 .nil))))) (by decide +kernel)
private theorem row8610 : Covered 8610 8611 :=
  one (certified_pair (j:=8610) (d:=387) p1186526527 p1186527301 (by decide +kernel))
private theorem p7706509 : Nat.Prime 7706509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p1186802387 : Nat.Prime 1186802387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (7706509, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7706509 .nil)))) (by decide +kernel)
private theorem p74175163 : Nat.Prime 74175163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2473, 1), (4999, 1)]) (.cons p2 (.cons p3 (.cons p2473 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p1186802609 : Nat.Prime 1186802609 :=
  certified_prime (a:=3) (f:=[(2, 4), (74175163, 1)]) (.cons p2 (.cons p74175163 .nil)) (by decide +kernel)
private theorem row8611 : Covered 8611 8612 :=
  one (certified_pair (j:=8611) (d:=111) p1186802387 p1186802609 (by decide +kernel))
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p23813 : Nat.Prime 23813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5953, 1)]) (.cons p2 (.cons p5953 .nil)) (by decide +kernel)
private theorem p1187078051 : Nat.Prime 1187078051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (997, 1), (23813, 1)]) (.cons p2 (.cons p5 (.cons p997 (.cons p23813 .nil)))) (by decide +kernel)
private theorem p2182129 : Nat.Prime 2182129 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 2), (269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p1187078177 : Nat.Prime 1187078177 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (2182129, 1)]) (.cons p2 (.cons p17 (.cons p2182129 .nil))) (by decide +kernel)
private theorem row8612 : Covered 8612 8613 :=
  one (certified_pair (j:=8612) (d:=63) p1187078051 p1187078177 (by decide +kernel))
private theorem p30911 : Nat.Prime 30911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (11, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p281 .nil)))) (by decide +kernel)
private theorem p1187353333 : Nat.Prime 1187353333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (97, 1), (30911, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p30911 .nil))))) (by decide +kernel)
private theorem p10369 : Nat.Prime 10369 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1187354191 : Nat.Prime 1187354191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (347, 1), (10369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p347 (.cons p10369 .nil)))))) (by decide +kernel)
private theorem row8613 : Covered 8613 8614 :=
  one (certified_pair (j:=8613) (d:=429) p1187353333 p1187354191 (by decide +kernel))
private theorem p405611 : Nat.Prime 405611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (863, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p863 .nil)))) (by decide +kernel)
private theorem p4867333 : Nat.Prime 4867333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (405611, 1)]) (.cons p2 (.cons p3 (.cons p405611 .nil))) (by decide +kernel)
private theorem p1187629253 : Nat.Prime 1187629253 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (4867333, 1)]) (.cons p2 (.cons p61 (.cons p4867333 .nil))) (by decide +kernel)
private theorem p8363 : Nat.Prime 8363 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p37 (.cons p113 .nil))) (by decide +kernel)
private theorem p1187629631 : Nat.Prime 1187629631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (1291, 1), (8363, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1291 (.cons p8363 .nil))))) (by decide +kernel)
private theorem row8614 : Covered 8614 8615 :=
  one (certified_pair (j:=8614) (d:=189) p1187629253 p1187629631 (by decide +kernel))
private theorem p1187904857 : Nat.Prime 1187904857 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (587, 1), (1931, 1)]) (.cons p2 (.cons p131 (.cons p587 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p15913 : Nat.Prime 15913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1187905451 : Nat.Prime 1187905451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1493, 1), (15913, 1)]) (.cons p2 (.cons p5 (.cons p1493 (.cons p15913 .nil)))) (by decide +kernel)
private theorem row8615 : Covered 8615 8616 :=
  one (certified_pair (j:=8615) (d:=297) p1187904857 p1187905451 (by decide +kernel))
private theorem p5500837 : Nat.Prime 5500837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (29, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p479 .nil))))) (by decide +kernel)
private theorem p1188180793 : Nat.Prime 1188180793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (5500837, 1)]) (.cons p2 (.cons p3 (.cons p5500837 .nil))) (by decide +kernel)
private theorem p303727 : Nat.Prime 303727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (223, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1214909 : Nat.Prime 1214909 :=
  certified_prime (a:=2) (f:=[(2, 2), (303727, 1)]) (.cons p2 (.cons p303727 .nil)) (by decide +kernel)
private theorem p1188181003 : Nat.Prime 1188181003 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (163, 1), (1214909, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1214909 .nil)))) (by decide +kernel)
private theorem row8616 : Covered 8616 8617 :=
  one (certified_pair (j:=8616) (d:=105) p1188180793 p1188181003 (by decide +kernel))
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1188456629 : Nat.Prime 1188456629 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (419, 1), (5413, 1)]) (.cons p2 (.cons p131 (.cons p419 (.cons p5413 .nil)))) (by decide +kernel)
private theorem p10939 : Nat.Prime 10939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p594228359 : Nat.Prime 594228359 :=
  certified_prime (a:=7) (f:=[(2, 1), (157, 1), (173, 1), (10939, 1)]) (.cons p2 (.cons p157 (.cons p173 (.cons p10939 .nil)))) (by decide +kernel)
private theorem p1188456719 : Nat.Prime 1188456719 :=
  certified_prime (a:=7) (f:=[(2, 1), (594228359, 1)]) (.cons p2 (.cons p594228359 .nil)) (by decide +kernel)
private theorem row8617 : Covered 8617 8618 :=
  one (certified_pair (j:=8617) (d:=45) p1188456629 p1188456719 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p1188732323 : Nat.Prime 1188732323 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (2393, 1), (10799, 1)]) (.cons p2 (.cons p23 (.cons p2393 (.cons p10799 .nil)))) (by decide +kernel)
private theorem p89513 : Nat.Prime 89513 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (167, 1)]) (.cons p2 (.cons p67 (.cons p167 .nil))) (by decide +kernel)
private theorem p1188732641 : Nat.Prime 1188732641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (83, 1), (89513, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p89513 .nil)))) (by decide +kernel)
private theorem row8618 : Covered 8618 8619 :=
  one (certified_pair (j:=8618) (d:=159) p1188732323 p1188732641 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p363611 : Nat.Prime 363611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (2797, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p1189007971 : Nat.Prime 1189007971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (363611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p363611 .nil))))) (by decide +kernel)
private theorem p1189008673 : Nat.Prime 1189008673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (89, 1), (317, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p317 (.cons p439 .nil))))) (by decide +kernel)
private theorem row8619 : Covered 8619 8620 :=
  one (certified_pair (j:=8619) (d:=351) p1189007971 p1189008673 (by decide +kernel))
private theorem p213977 : Nat.Prime 213977 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (3821, 1)]) (.cons p2 (.cons p7 (.cons p3821 .nil))) (by decide +kernel)
private theorem p1189284167 : Nat.Prime 1189284167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (397, 1), (213977, 1)]) (.cons p2 (.cons p7 (.cons p397 (.cons p213977 .nil)))) (by decide +kernel)
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p1189284221 : Nat.Prime 1189284221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5843, 1), (10177, 1)]) (.cons p2 (.cons p5 (.cons p5843 (.cons p10177 .nil)))) (by decide +kernel)
private theorem row8620 : Covered 8620 8621 :=
  one (certified_pair (j:=8620) (d:=27) p1189284167 p1189284221 (by decide +kernel))
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p178559 : Nat.Prime 178559 :=
  certified_prime (a:=19) (f:=[(2, 1), (73, 1), (1223, 1)]) (.cons p2 (.cons p73 (.cons p1223 .nil))) (by decide +kernel)
private theorem p1189560059 : Nat.Prime 1189560059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3331, 1), (178559, 1)]) (.cons p2 (.cons p3331 (.cons p178559 .nil))) (by decide +kernel)
private theorem p261787 : Nat.Prime 261787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p271 .nil))))) (by decide +kernel)
private theorem p148695017 : Nat.Prime 148695017 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (261787, 1)]) (.cons p2 (.cons p71 (.cons p261787 .nil))) (by decide +kernel)
private theorem p1189560137 : Nat.Prime 1189560137 :=
  certified_prime (a:=3) (f:=[(2, 3), (148695017, 1)]) (.cons p2 (.cons p148695017 .nil)) (by decide +kernel)
private theorem row8621 : Covered 8621 8622 :=
  one (certified_pair (j:=8621) (d:=39) p1189560059 p1189560137 (by decide +kernel))
private theorem p1133177 : Nat.Prime 1133177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (79, 1), (163, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1189835851 : Nat.Prime 1189835851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (1133177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1133177 .nil))))) (by decide +kernel)
private theorem p1189836217 : Nat.Prime 1189836217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (307, 1), (5981, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p5981 .nil)))) (by decide +kernel)
private theorem row8622 : Covered 8622 8623 :=
  one (certified_pair (j:=8622) (d:=183) p1189835851 p1189836217 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p33329 : Nat.Prime 33329 :=
  certified_prime (a:=3) (f:=[(2, 4), (2083, 1)]) (.cons p2 (.cons p2083 .nil)) (by decide +kernel)
private theorem p1190111933 : Nat.Prime 1190111933 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (113, 1), (33329, 1)]) (.cons p2 (.cons p79 (.cons p113 (.cons p33329 .nil)))) (by decide +kernel)
private theorem p17001601 : Nat.Prime 17001601 :=
  certified_prime (a:=31) (f:=[(2, 7), (3, 1), (5, 2), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p1190112071 : Nat.Prime 1190112071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17001601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17001601 .nil)))) (by decide +kernel)
private theorem row8623 : Covered 8623 8624 :=
  one (certified_pair (j:=8623) (d:=69) p1190111933 p1190112071 (by decide +kernel))
private theorem p2188213 : Nat.Prime 2188213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1190387873 : Nat.Prime 1190387873 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (2188213, 1)]) (.cons p2 (.cons p17 (.cons p2188213 .nil))) (by decide +kernel)
private theorem p1190388131 : Nat.Prime 1190388131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (71, 1), (157, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p71 (.cons p157 (.cons p181 .nil)))))) (by decide +kernel)
private theorem row8624 : Covered 8624 8625 :=
  one (certified_pair (j:=8624) (d:=129) p1190387873 p1190388131 (by decide +kernel))
private theorem p20639 : Nat.Prime 20639 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (607, 1)]) (.cons p2 (.cons p17 (.cons p607 .nil))) (by decide +kernel)
private theorem p1190663911 : Nat.Prime 1190663911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (641, 1), (20639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 (.cons p20639 .nil))))) (by decide +kernel)
private theorem p530599 : Nat.Prime 530599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (191, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p463 .nil)))) (by decide +kernel)
private theorem p1190664157 : Nat.Prime 1190664157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (530599, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p530599 .nil))))) (by decide +kernel)
private theorem row8625 : Covered 8625 8626 :=
  one (certified_pair (j:=8625) (d:=123) p1190663911 p1190664157 (by decide +kernel))
private theorem p7088929 : Nat.Prime 7088929 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (7, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p137 .nil))))) (by decide +kernel)
private theorem p297735019 : Nat.Prime 297735019 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (7088929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7088929 .nil)))) (by decide +kernel)
private theorem p1190940077 : Nat.Prime 1190940077 :=
  certified_prime (a:=2) (f:=[(2, 2), (297735019, 1)]) (.cons p2 (.cons p297735019 .nil)) (by decide +kernel)
private theorem p10957 : Nat.Prime 10957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p635507 : Nat.Prime 635507 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (10957, 1)]) (.cons p2 (.cons p29 (.cons p10957 .nil))) (by decide +kernel)
private theorem p1190940119 : Nat.Prime 1190940119 :=
  certified_prime (a:=13) (f:=[(2, 1), (937, 1), (635507, 1)]) (.cons p2 (.cons p937 (.cons p635507 .nil))) (by decide +kernel)
private theorem row8626 : Covered 8626 8627 :=
  one (certified_pair (j:=8626) (d:=21) p1190940077 p1190940119 (by decide +kernel))
private theorem p12853 : Nat.Prime 12853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1191216041 : Nat.Prime 1191216041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (331, 1), (12853, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p331 (.cons p12853 .nil))))) (by decide +kernel)
private theorem p576581 : Nat.Prime 576581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (127, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1191216347 : Nat.Prime 1191216347 :=
  certified_prime (a:=2) (f:=[(2, 1), (1033, 1), (576581, 1)]) (.cons p2 (.cons p1033 (.cons p576581 .nil))) (by decide +kernel)
private theorem row8627 : Covered 8627 8628 :=
  one (certified_pair (j:=8627) (d:=153) p1191216041 p1191216347 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1927979 : Nat.Prime 1927979 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (2557, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p1191491023 : Nat.Prime 1191491023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (1927979, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1927979 .nil)))) (by decide +kernel)
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p1191493621 : Nat.Prime 1191493621 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (41, 1), (9497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p9497 .nil)))))) (by decide +kernel)
private theorem row8628 : Covered 8628 8629 :=
  one (certified_pair (j:=8628) (d:=1299) p1191491023 p1191493621 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p148193 : Nat.Prime 148193 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (421, 1)]) (.cons p2 (.cons p11 (.cons p421 .nil))) (by decide +kernel)
private theorem p1191768107 : Nat.Prime 1191768107 :=
  certified_prime (a:=2) (f:=[(2, 1), (4021, 1), (148193, 1)]) (.cons p2 (.cons p4021 (.cons p148193 .nil))) (by decide +kernel)
private theorem p127217 : Nat.Prime 127217 :=
  certified_prime (a:=3) (f:=[(2, 4), (7951, 1)]) (.cons p2 (.cons p7951 .nil)) (by decide +kernel)
private theorem p1191768857 : Nat.Prime 1191768857 :=
  certified_prime (a:=3) (f:=[(2, 3), (1171, 1), (127217, 1)]) (.cons p2 (.cons p1171 (.cons p127217 .nil))) (by decide +kernel)
private theorem row8629 : Covered 8629 8630 :=
  one (certified_pair (j:=8629) (d:=375) p1191768107 p1191768857 (by decide +kernel))
private theorem p47363 : Nat.Prime 47363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p199 .nil)))) (by decide +kernel)
private theorem p94727 : Nat.Prime 94727 :=
  certified_prime (a:=5) (f:=[(2, 1), (47363, 1)]) (.cons p2 (.cons p47363 .nil)) (by decide +kernel)
private theorem p1192044569 : Nat.Prime 1192044569 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (13, 1), (94727, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p94727 .nil)))) (by decide +kernel)
private theorem p1345423 : Nat.Prime 1345423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p367 .nil))))) (by decide +kernel)
private theorem p1192044779 : Nat.Prime 1192044779 :=
  certified_prime (a:=2) (f:=[(2, 1), (443, 1), (1345423, 1)]) (.cons p2 (.cons p443 (.cons p1345423 .nil))) (by decide +kernel)
private theorem row8630 : Covered 8630 8631 :=
  one (certified_pair (j:=8630) (d:=105) p1192044569 p1192044779 (by decide +kernel))
private theorem p198720143 : Nat.Prime 198720143 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (359, 1), (4691, 1)]) (.cons p2 (.cons p59 (.cons p359 (.cons p4691 .nil)))) (by decide +kernel)
private theorem p1192320859 : Nat.Prime 1192320859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (198720143, 1)]) (.cons p2 (.cons p3 (.cons p198720143 .nil))) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p16560013 : Nat.Prime 16560013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (137, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p1439 .nil))))) (by decide +kernel)
private theorem p1192320937 : Nat.Prime 1192320937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (16560013, 1)]) (.cons p2 (.cons p3 (.cons p16560013 .nil))) (by decide +kernel)
private theorem row8631 : Covered 8631 8632 :=
  one (certified_pair (j:=8631) (d:=39) p1192320859 p1192320937 (by decide +kernel))
private theorem p596298539 : Nat.Prime 596298539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2531, 1), (10709, 1)]) (.cons p2 (.cons p11 (.cons p2531 (.cons p10709 .nil)))) (by decide +kernel)
private theorem p1192597079 : Nat.Prime 1192597079 :=
  certified_prime (a:=7) (f:=[(2, 1), (596298539, 1)]) (.cons p2 (.cons p596298539 .nil)) (by decide +kernel)
private theorem p27283 : Nat.Prime 27283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p4547 .nil))) (by decide +kernel)
private theorem p436529 : Nat.Prime 436529 :=
  certified_prime (a:=3) (f:=[(2, 4), (27283, 1)]) (.cons p2 (.cons p27283 .nil)) (by decide +kernel)
private theorem p1192597229 : Nat.Prime 1192597229 :=
  certified_prime (a:=2) (f:=[(2, 2), (683, 1), (436529, 1)]) (.cons p2 (.cons p683 (.cons p436529 .nil))) (by decide +kernel)
private theorem row8632 : Covered 8632 8633 :=
  one (certified_pair (j:=8632) (d:=75) p1192597079 p1192597229 (by decide +kernel))
private theorem p282671 : Nat.Prime 282671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (1229, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p1192871621 : Nat.Prime 1192871621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (211, 1), (282671, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p282671 .nil)))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p8011 : Nat.Prime 8011 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p224309 : Nat.Prime 224309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (8011, 1)]) (.cons p2 (.cons p7 (.cons p8011 .nil))) (by decide +kernel)
private theorem p1192875263 : Nat.Prime 1192875263 :=
  certified_prime (a:=5) (f:=[(2, 1), (2659, 1), (224309, 1)]) (.cons p2 (.cons p2659 (.cons p224309 .nil))) (by decide +kernel)
private theorem row8633 : Covered 8633 8634 :=
  one (certified_pair (j:=8633) (d:=1821) p1192871621 p1192875263 (by decide +kernel))
private theorem p73651 : Nat.Prime 73651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p441907 : Nat.Prime 441907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73651, 1)]) (.cons p2 (.cons p3 (.cons p73651 .nil))) (by decide +kernel)
private theorem p2651443 : Nat.Prime 2651443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (441907, 1)]) (.cons p2 (.cons p3 (.cons p441907 .nil))) (by decide +kernel)
private theorem p1193149351 : Nat.Prime 1193149351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (2651443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2651443 .nil)))) (by decide +kernel)
private theorem p1400411 : Nat.Prime 1400411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (29, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p439 .nil))))) (by decide +kernel)
private theorem p1193150173 : Nat.Prime 1193150173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (1400411, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1400411 .nil)))) (by decide +kernel)
private theorem row8634 : Covered 8634 8635 :=
  one (certified_pair (j:=8634) (d:=411) p1193149351 p1193150173 (by decide +kernel))
private theorem p761113 : Nat.Prime 761113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p85244657 : Nat.Prime 85244657 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (761113, 1)]) (.cons p2 (.cons p7 (.cons p761113 .nil))) (by decide +kernel)
private theorem p1193425199 : Nat.Prime 1193425199 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (85244657, 1)]) (.cons p2 (.cons p7 (.cons p85244657 .nil))) (by decide +kernel)
private theorem p857347 : Nat.Prime 857347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (137, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p149 .nil))))) (by decide +kernel)
private theorem p298356757 : Nat.Prime 298356757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (857347, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p857347 .nil)))) (by decide +kernel)
private theorem p1193427029 : Nat.Prime 1193427029 :=
  certified_prime (a:=2) (f:=[(2, 2), (298356757, 1)]) (.cons p2 (.cons p298356757 .nil)) (by decide +kernel)
private theorem row8635 : Covered 8635 8636 :=
  one (certified_pair (j:=8635) (d:=915) p1193425199 p1193427029 (by decide +kernel))
private theorem p484457 : Nat.Prime 484457 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p211 .nil)))) (by decide +kernel)
private theorem p85264433 : Nat.Prime 85264433 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (484457, 1)]) (.cons p2 (.cons p11 (.cons p484457 .nil))) (by decide +kernel)
private theorem p1193702063 : Nat.Prime 1193702063 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (85264433, 1)]) (.cons p2 (.cons p7 (.cons p85264433 .nil))) (by decide +kernel)
private theorem p2260801 : Nat.Prime 2260801 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p298425733 : Nat.Prime 298425733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (2260801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2260801 .nil)))) (by decide +kernel)
private theorem p1193702933 : Nat.Prime 1193702933 :=
  certified_prime (a:=2) (f:=[(2, 2), (298425733, 1)]) (.cons p2 (.cons p298425733 .nil)) (by decide +kernel)
private theorem row8636 : Covered 8636 8637 :=
  one (certified_pair (j:=8636) (d:=435) p1193702063 p1193702933 (by decide +kernel))
private theorem p1193978761 : Nat.Prime 1193978761 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (23, 1), (107, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p107 (.cons p311 .nil))))))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p10867 : Nat.Prime 10867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p1811 .nil))) (by decide +kernel)
private theorem p28428073 : Nat.Prime 28428073 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (109, 1), (10867, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p10867 .nil)))) (by decide +kernel)
private theorem p1193979067 : Nat.Prime 1193979067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (28428073, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p28428073 .nil)))) (by decide +kernel)
private theorem row8637 : Covered 8637 8638 :=
  one (certified_pair (j:=8637) (d:=153) p1193978761 p1193979067 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p38053 : Nat.Prime 38053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p1194255353 : Nat.Prime 1194255353 :=
  certified_prime (a:=3) (f:=[(2, 3), (3923, 1), (38053, 1)]) (.cons p2 (.cons p3923 (.cons p38053 .nil))) (by decide +kernel)
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1194255371 : Nat.Prime 1194255371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (197, 1), (7873, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p197 (.cons p7873 .nil)))))) (by decide +kernel)
private theorem row8638 : Covered 8638 8639 :=
  one (certified_pair (j:=8638) (d:=9) p1194255353 p1194255371 (by decide +kernel))
private theorem p2389063 : Nat.Prime 2389063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (109, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p281 .nil))))) (by decide +kernel)
private theorem p23890631 : Nat.Prime 23890631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2389063, 1)]) (.cons p2 (.cons p5 (.cons p2389063 .nil))) (by decide +kernel)
private theorem p1194531551 : Nat.Prime 1194531551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (23890631, 1)]) (.cons p2 (.cons p5 (.cons p23890631 .nil))) (by decide +kernel)
private theorem p18433 : Nat.Prime 18433 :=
  certified_prime (a:=5) (f:=[(2, 11), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1194532133 : Nat.Prime 1194532133 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (953, 1), (18433, 1)]) (.cons p2 (.cons p17 (.cons p953 (.cons p18433 .nil)))) (by decide +kernel)
private theorem row8639 : Covered 8639 8640 :=
  one (certified_pair (j:=8639) (d:=291) p1194531551 p1194532133 (by decide +kernel))
private theorem p25303 : Nat.Prime 25303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4217, 1)]) (.cons p2 (.cons p3 (.cons p4217 .nil))) (by decide +kernel)
private theorem p1194807661 : Nat.Prime 1194807661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (787, 1), (25303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p787 (.cons p25303 .nil))))) (by decide +kernel)
private theorem p96997 : Nat.Prime 96997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1194809047 : Nat.Prime 1194809047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2053, 1), (96997, 1)]) (.cons p2 (.cons p3 (.cons p2053 (.cons p96997 .nil)))) (by decide +kernel)
private theorem row8640 : Covered 8640 8641 :=
  one (certified_pair (j:=8640) (d:=693) p1194807661 p1194809047 (by decide +kernel))
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1195084703 : Nat.Prime 1195084703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (89, 1), (137, 1), (7001, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p137 (.cons p7001 .nil))))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1195085093 : Nat.Prime 1195085093 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (2521, 1), (3823, 1)]) (.cons p2 (.cons p31 (.cons p2521 (.cons p3823 .nil)))) (by decide +kernel)
private theorem row8641 : Covered 8641 8642 :=
  one (certified_pair (j:=8641) (d:=195) p1195084703 p1195085093 (by decide +kernel))
private theorem p14942017 : Nat.Prime 14942017 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (8647, 1)]) (.cons p2 (.cons p3 (.cons p8647 .nil))) (by decide +kernel)
private theorem p59768069 : Nat.Prime 59768069 :=
  certified_prime (a:=2) (f:=[(2, 2), (14942017, 1)]) (.cons p2 (.cons p14942017 .nil)) (by decide +kernel)
private theorem p1195361381 : Nat.Prime 1195361381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59768069, 1)]) (.cons p2 (.cons p5 (.cons p59768069 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p530329 : Nat.Prime 530329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p1195361567 : Nat.Prime 1195361567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (23, 1), (530329, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p530329 .nil)))) (by decide +kernel)
private theorem row8642 : Covered 8642 8643 :=
  one (certified_pair (j:=8642) (d:=93) p1195361381 p1195361567 (by decide +kernel))
private theorem p127739 : Nat.Prime 127739 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 3)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p3065737 : Nat.Prime 3065737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (127739, 1)]) (.cons p2 (.cons p3 (.cons p127739 .nil))) (by decide +kernel)
private theorem p1195637431 : Nat.Prime 1195637431 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (3065737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p3065737 .nil))))) (by decide +kernel)
private theorem p1195638733 : Nat.Prime 1195638733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (521, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p787 .nil)))) (by decide +kernel)
private theorem row8643 : Covered 8643 8644 :=
  one (certified_pair (j:=8643) (d:=651) p1195637431 p1195638733 (by decide +kernel))
private theorem p17257 : Nat.Prime 17257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p310627 : Nat.Prime 310627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17257, 1)]) (.cons p2 (.cons p3 (.cons p17257 .nil))) (by decide +kernel)
private theorem p1195913951 : Nat.Prime 1195913951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (310627, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p310627 .nil))))) (by decide +kernel)
private theorem p67141 : Nat.Prime 67141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 .nil)))) (by decide +kernel)
private theorem p1195915493 : Nat.Prime 1195915493 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (73, 1), (67141, 1)]) (.cons p2 (.cons p61 (.cons p73 (.cons p67141 .nil)))) (by decide +kernel)
private theorem row8644 : Covered 8644 8645 :=
  one (certified_pair (j:=8644) (d:=771) p1195913951 p1195915493 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p40853 : Nat.Prime 40853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1459, 1)]) (.cons p2 (.cons p7 (.cons p1459 .nil))) (by decide +kernel)
private theorem p81707 : Nat.Prime 81707 :=
  certified_prime (a:=2) (f:=[(2, 1), (40853, 1)]) (.cons p2 (.cons p40853 .nil)) (by decide +kernel)
private theorem p1960969 : Nat.Prime 1960969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (81707, 1)]) (.cons p2 (.cons p3 (.cons p81707 .nil))) (by decide +kernel)
private theorem p1196191091 : Nat.Prime 1196191091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (1960969, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p1960969 .nil)))) (by decide +kernel)
private theorem p10680283 : Nat.Prime 10680283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (97, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p1196191697 : Nat.Prime 1196191697 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (10680283, 1)]) (.cons p2 (.cons p7 (.cons p10680283 .nil))) (by decide +kernel)
private theorem row8645 : Covered 8645 8646 :=
  one (certified_pair (j:=8645) (d:=303) p1196191091 p1196191697 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p44641 : Nat.Prime 44641 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1196468083 : Nat.Prime 1196468083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1489, 1), (44641, 1)]) (.cons p2 (.cons p3 (.cons p1489 (.cons p44641 .nil)))) (by decide +kernel)
private theorem p1196468113 : Nat.Prime 1196468113 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (7, 1), (37, 1), (157, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p157 (.cons p613 .nil)))))) (by decide +kernel)
private theorem row8646 : Covered 8646 8647 :=
  one (certified_pair (j:=8646) (d:=15) p1196468083 p1196468113 (by decide +kernel))
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p399181 : Nat.Prime 399181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (6653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6653 .nil)))) (by decide +kernel)
private theorem p1196744639 : Nat.Prime 1196744639 :=
  certified_prime (a:=29) (f:=[(2, 1), (1499, 1), (399181, 1)]) (.cons p2 (.cons p1499 (.cons p399181 .nil))) (by decide +kernel)
private theorem p6233047 : Nat.Prime 6233047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (31, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p299186257 : Nat.Prime 299186257 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (6233047, 1)]) (.cons p2 (.cons p3 (.cons p6233047 .nil))) (by decide +kernel)
private theorem p1196745029 : Nat.Prime 1196745029 :=
  certified_prime (a:=2) (f:=[(2, 2), (299186257, 1)]) (.cons p2 (.cons p299186257 .nil)) (by decide +kernel)
private theorem row8647 : Covered 8647 8648 :=
  one (certified_pair (j:=8647) (d:=195) p1196744639 p1196745029 (by decide +kernel))
private theorem p24937949 : Nat.Prime 24937949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (103, 1), (8647, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p8647 .nil)))) (by decide +kernel)
private theorem p299255389 : Nat.Prime 299255389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (24937949, 1)]) (.cons p2 (.cons p3 (.cons p24937949 .nil))) (by decide +kernel)
private theorem p1197021557 : Nat.Prime 1197021557 :=
  certified_prime (a:=2) (f:=[(2, 2), (299255389, 1)]) (.cons p2 (.cons p299255389 .nil)) (by decide +kernel)
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p35206519 : Nat.Prime 35206519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (971, 1), (6043, 1)]) (.cons p2 (.cons p3 (.cons p971 (.cons p6043 .nil)))) (by decide +kernel)
private theorem p1197021647 : Nat.Prime 1197021647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (35206519, 1)]) (.cons p2 (.cons p17 (.cons p35206519 .nil))) (by decide +kernel)
private theorem row8648 : Covered 8648 8649 :=
  one (certified_pair (j:=8648) (d:=45) p1197021557 p1197021647 (by decide +kernel))
private theorem p464069 : Nat.Prime 464069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1), (199, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p199 .nil)))) (by decide +kernel)
private theorem p1197298021 : Nat.Prime 1197298021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (43, 1), (464069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p464069 .nil))))) (by decide +kernel)
private theorem p81019 : Nat.Prime 81019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p643 .nil)))) (by decide +kernel)
private theorem p1197298783 : Nat.Prime 1197298783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (821, 1), (81019, 1)]) (.cons p2 (.cons p3 (.cons p821 (.cons p81019 .nil)))) (by decide +kernel)
private theorem row8649 : Covered 8649 8650 :=
  one (certified_pair (j:=8649) (d:=381) p1197298021 p1197298783 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p1197575051 : Nat.Prime 1197575051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (499, 1), (6857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p499 (.cons p6857 .nil))))) (by decide +kernel)
private theorem p27457 : Nat.Prime 27457 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p109829 : Nat.Prime 109829 :=
  certified_prime (a:=2) (f:=[(2, 2), (27457, 1)]) (.cons p2 (.cons p27457 .nil)) (by decide +kernel)
private theorem p1197575417 : Nat.Prime 1197575417 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (47, 1), (109829, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p109829 .nil)))) (by decide +kernel)
private theorem row8650 : Covered 8650 8651 :=
  one (certified_pair (j:=8650) (d:=183) p1197575051 p1197575417 (by decide +kernel))
private theorem p598925891 : Nat.Prime 598925891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (1381, 1), (1399, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1381 (.cons p1399 .nil))))) (by decide +kernel)
private theorem p1197851783 : Nat.Prime 1197851783 :=
  certified_prime (a:=5) (f:=[(2, 1), (598925891, 1)]) (.cons p2 (.cons p598925891 .nil)) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p299463103 : Nat.Prime 299463103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1567, 1), (3539, 1)]) (.cons p2 (.cons p3 (.cons p1567 (.cons p3539 .nil)))) (by decide +kernel)
private theorem p1197852413 : Nat.Prime 1197852413 :=
  certified_prime (a:=2) (f:=[(2, 2), (299463103, 1)]) (.cons p2 (.cons p299463103 .nil)) (by decide +kernel)
private theorem row8651 : Covered 8651 8652 :=
  one (certified_pair (j:=8651) (d:=315) p1197851783 p1197852413 (by decide +kernel))
private theorem p186799 : Nat.Prime 186799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p191 .nil)))) (by decide +kernel)
private theorem p1198128787 : Nat.Prime 1198128787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1069, 1), (186799, 1)]) (.cons p2 (.cons p3 (.cons p1069 (.cons p186799 .nil)))) (by decide +kernel)
private theorem p34429 : Nat.Prime 34429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p151 .nil)))) (by decide +kernel)
private theorem p1198129201 : Nat.Prime 1198129201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (29, 1), (34429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p34429 .nil))))) (by decide +kernel)
private theorem row8652 : Covered 8652 8653 :=
  one (certified_pair (j:=8652) (d:=207) p1198128787 p1198129201 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p53201 : Nat.Prime 53201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1198405727 : Nat.Prime 1198405727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1609, 1), (53201, 1)]) (.cons p2 (.cons p7 (.cons p1609 (.cons p53201 .nil)))) (by decide +kernel)
private theorem p211583 : Nat.Prime 211583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p127 .nil)))) (by decide +kernel)
private theorem p299601529 : Nat.Prime 299601529 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (59, 1), (211583, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p211583 .nil)))) (by decide +kernel)
private theorem p1198406117 : Nat.Prime 1198406117 :=
  certified_prime (a:=2) (f:=[(2, 2), (299601529, 1)]) (.cons p2 (.cons p299601529 .nil)) (by decide +kernel)
private theorem row8653 : Covered 8653 8654 :=
  one (certified_pair (j:=8653) (d:=195) p1198405727 p1198406117 (by decide +kernel))
private theorem p325729 : Nat.Prime 325729 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 3), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p13029161 : Nat.Prime 13029161 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (325729, 1)]) (.cons p2 (.cons p5 (.cons p325729 .nil))) (by decide +kernel)
private theorem p1198682813 : Nat.Prime 1198682813 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (13029161, 1)]) (.cons p2 (.cons p23 (.cons p13029161 .nil))) (by decide +kernel)
private theorem p86861 : Nat.Prime 86861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1042333 : Nat.Prime 1042333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (86861, 1)]) (.cons p2 (.cons p3 (.cons p86861 .nil))) (by decide +kernel)
private theorem p1198682951 : Nat.Prime 1198682951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (23, 1), (1042333, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1042333 .nil)))) (by decide +kernel)
private theorem row8654 : Covered 8654 8655 :=
  one (certified_pair (j:=8654) (d:=69) p1198682813 p1198682951 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p33304433 : Nat.Prime 33304433 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (103, 1), (2887, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p1198959589 : Nat.Prime 1198959589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (33304433, 1)]) (.cons p2 (.cons p3 (.cons p33304433 .nil))) (by decide +kernel)
private theorem p1198960159 : Nat.Prime 1198960159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (97, 1), (137, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p137 (.cons p1367 .nil)))))) (by decide +kernel)
private theorem row8655 : Covered 8655 8656 :=
  one (certified_pair (j:=8655) (d:=285) p1198959589 p1198960159 (by decide +kernel))
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p1199236397 : Nat.Prime 1199236397 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (839, 1), (7603, 1)]) (.cons p2 (.cons p47 (.cons p839 (.cons p7603 .nil)))) (by decide +kernel)
private theorem p42829907 : Nat.Prime 42829907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (227, 1), (13477, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p13477 .nil)))) (by decide +kernel)
private theorem p599618699 : Nat.Prime 599618699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (42829907, 1)]) (.cons p2 (.cons p7 (.cons p42829907 .nil))) (by decide +kernel)
private theorem p1199237399 : Nat.Prime 1199237399 :=
  certified_prime (a:=17) (f:=[(2, 1), (599618699, 1)]) (.cons p2 (.cons p599618699 .nil)) (by decide +kernel)
private theorem row8656 : Covered 8656 8657 :=
  one (certified_pair (j:=8656) (d:=501) p1199236397 p1199237399 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p33613 : Nat.Prime 33613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p2801 .nil))) (by decide +kernel)
private theorem p1199513519 : Nat.Prime 1199513519 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2549, 1), (33613, 1)]) (.cons p2 (.cons p7 (.cons p2549 (.cons p33613 .nil)))) (by decide +kernel)
private theorem p176503 : Nat.Prime 176503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p1199514389 : Nat.Prime 1199514389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1699, 1), (176503, 1)]) (.cons p2 (.cons p1699 (.cons p176503 .nil))) (by decide +kernel)
private theorem row8657 : Covered 8657 8658 :=
  one (certified_pair (j:=8657) (d:=435) p1199513519 p1199514389 (by decide +kernel))
private theorem p514049 : Nat.Prime 514049 :=
  certified_prime (a:=3) (f:=[(2, 11), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p1199790367 : Nat.Prime 1199790367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (389, 1), (514049, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p514049 .nil)))) (by decide +kernel)
private theorem p38873 : Nat.Prime 38873 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (113, 1)]) (.cons p2 (.cons p43 (.cons p113 .nil))) (by decide +kernel)
private theorem p77747 : Nat.Prime 77747 :=
  certified_prime (a:=2) (f:=[(2, 1), (38873, 1)]) (.cons p2 (.cons p38873 .nil)) (by decide +kernel)
private theorem p99982643 : Nat.Prime 99982643 :=
  certified_prime (a:=2) (f:=[(2, 1), (643, 1), (77747, 1)]) (.cons p2 (.cons p643 (.cons p77747 .nil))) (by decide +kernel)
private theorem p1199791717 : Nat.Prime 1199791717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (99982643, 1)]) (.cons p2 (.cons p3 (.cons p99982643 .nil))) (by decide +kernel)
private theorem row8658 : Covered 8658 8659 :=
  one (certified_pair (j:=8658) (d:=675) p1199790367 p1199791717 (by decide +kernel))
private theorem p455261 : Nat.Prime 455261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (17, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p103 .nil))))) (by decide +kernel)
private theorem p1200067997 : Nat.Prime 1200067997 :=
  certified_prime (a:=2) (f:=[(2, 2), (659, 1), (455261, 1)]) (.cons p2 (.cons p659 (.cons p455261 .nil))) (by decide +kernel)
private theorem p386371 : Nat.Prime 386371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 6), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1200068327 : Nat.Prime 1200068327 :=
  certified_prime (a:=5) (f:=[(2, 1), (1553, 1), (386371, 1)]) (.cons p2 (.cons p1553 (.cons p386371 .nil))) (by decide +kernel)
private theorem row8659 : Covered 8659 8660 :=
  one (certified_pair (j:=8659) (d:=165) p1200067997 p1200068327 (by decide +kernel))
private theorem p178889 : Nat.Prime 178889 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (379, 1)]) (.cons p2 (.cons p59 (.cons p379 .nil))) (by decide +kernel)
private theorem p1200345191 : Nat.Prime 1200345191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (61, 1), (178889, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 (.cons p178889 .nil))))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p1200345437 : Nat.Prime 1200345437 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 2), (353, 1), (1607, 1)]) (.cons p2 (.cons p23 (.cons p353 (.cons p1607 .nil)))) (by decide +kernel)
private theorem row8660 : Covered 8660 8661 :=
  one (certified_pair (j:=8660) (d:=123) p1200345191 p1200345437 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p4083749 : Nat.Prime 4083749 :=
  certified_prime (a:=2) (f:=[(2, 2), (887, 1), (1151, 1)]) (.cons p2 (.cons p887 (.cons p1151 .nil))) (by decide +kernel)
private theorem p1200622207 : Nat.Prime 1200622207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (4083749, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4083749 .nil)))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p129769 : Nat.Prime 129769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5407, 1)]) (.cons p2 (.cons p3 (.cons p5407 .nil))) (by decide +kernel)
private theorem p1200622789 : Nat.Prime 1200622789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (257, 1), (129769, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p129769 .nil)))) (by decide +kernel)
private theorem row8661 : Covered 8661 8662 :=
  one (certified_pair (j:=8661) (d:=291) p1200622207 p1200622789 (by decide +kernel))
private theorem p21503 : Nat.Prime 21503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (827, 1)]) (.cons p2 (.cons p13 (.cons p827 .nil))) (by decide +kernel)
private theorem p300224887 : Nat.Prime 300224887 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (179, 1), (21503, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 (.cons p21503 .nil))))) (by decide +kernel)
private theorem p1200899549 : Nat.Prime 1200899549 :=
  certified_prime (a:=2) (f:=[(2, 2), (300224887, 1)]) (.cons p2 (.cons p300224887 .nil)) (by decide +kernel)
private theorem p413533 : Nat.Prime 413533 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p547 .nil)))) (by decide +kernel)
private theorem p27293179 : Nat.Prime 27293179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (413533, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p413533 .nil)))) (by decide +kernel)
private theorem p600449939 : Nat.Prime 600449939 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (27293179, 1)]) (.cons p2 (.cons p11 (.cons p27293179 .nil))) (by decide +kernel)
private theorem p1200899879 : Nat.Prime 1200899879 :=
  certified_prime (a:=7) (f:=[(2, 1), (600449939, 1)]) (.cons p2 (.cons p600449939 .nil)) (by decide +kernel)
private theorem row8662 : Covered 8662 8663 :=
  one (certified_pair (j:=8662) (d:=165) p1200899549 p1200899879 (by decide +kernel))
private theorem p978157 : Nat.Prime 978157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (3019, 1)]) (.cons p2 (.cons p3 (.cons p3019 .nil))) (by decide +kernel)
private theorem p1201176797 : Nat.Prime 1201176797 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (978157, 1)]) (.cons p2 (.cons p307 (.cons p978157 .nil))) (by decide +kernel)
private theorem p42979 : Nat.Prime 42979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p35328739 : Nat.Prime 35328739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (42979, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p42979 .nil)))) (by decide +kernel)
private theorem p1201177127 : Nat.Prime 1201177127 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (35328739, 1)]) (.cons p2 (.cons p17 (.cons p35328739 .nil))) (by decide +kernel)
private theorem row8663 : Covered 8663 8664 :=
  one (certified_pair (j:=8663) (d:=165) p1201176797 p1201177127 (by decide +kernel))
private theorem p18061 : Nat.Prime 18061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1201453843 : Nat.Prime 1201453843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11087, 1), (18061, 1)]) (.cons p2 (.cons p3 (.cons p11087 (.cons p18061 .nil)))) (by decide +kernel)
private theorem p556229 : Nat.Prime 556229 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (577, 1)]) (.cons p2 (.cons p241 (.cons p577 .nil))) (by decide +kernel)
private theorem p1201454641 : Nat.Prime 1201454641 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (556229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p556229 .nil)))) (by decide +kernel)
private theorem row8664 : Covered 8664 8665 :=
  one (certified_pair (j:=8664) (d:=399) p1201453843 p1201454641 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p83257 : Nat.Prime 83257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3469, 1)]) (.cons p2 (.cons p3 (.cons p3469 .nil))) (by decide +kernel)
private theorem p1201731539 : Nat.Prime 1201731539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1031, 1), (83257, 1)]) (.cons p2 (.cons p7 (.cons p1031 (.cons p83257 .nil)))) (by decide +kernel)
private theorem p950737 : Nat.Prime 950737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p683 .nil)))) (by decide +kernel)
private theorem p1201731569 : Nat.Prime 1201731569 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (950737, 1)]) (.cons p2 (.cons p79 (.cons p950737 .nil))) (by decide +kernel)
private theorem row8665 : Covered 8665 8666 :=
  one (certified_pair (j:=8665) (d:=15) p1201731539 p1201731569 (by decide +kernel))
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p391789 : Nat.Prime 391789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (10883, 1)]) (.cons p2 (.cons p3 (.cons p10883 .nil))) (by decide +kernel)
private theorem p46231103 : Nat.Prime 46231103 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (391789, 1)]) (.cons p2 (.cons p59 (.cons p391789 .nil))) (by decide +kernel)
private theorem p1202008679 : Nat.Prime 1202008679 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (46231103, 1)]) (.cons p2 (.cons p13 (.cons p46231103 .nil))) (by decide +kernel)
private theorem p8429 : Nat.Prime 8429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p1202009117 : Nat.Prime 1202009117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (463, 1), (8429, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p463 (.cons p8429 .nil))))) (by decide +kernel)
private theorem row8666 : Covered 8666 8667 :=
  one (certified_pair (j:=8666) (d:=219) p1202008679 p1202009117 (by decide +kernel))
private theorem p1202285767 : Nat.Prime 1202285767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (409, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p409 (.cons p4049 .nil))))) (by decide +kernel)
private theorem p28183 : Nat.Prime 28183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1202286781 : Nat.Prime 1202286781 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (79, 1), (28183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p28183 .nil))))) (by decide +kernel)
private theorem row8667 : Covered 8667 8668 :=
  one (certified_pair (j:=8667) (d:=507) p1202285767 p1202286781 (by decide +kernel))
private theorem p456901 : Nat.Prime 456901 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 2), (1523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p1202563433 : Nat.Prime 1202563433 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (47, 1), (456901, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p456901 .nil)))) (by decide +kernel)
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p70573 : Nat.Prime 70573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5881, 1)]) (.cons p2 (.cons p3 (.cons p5881 .nil))) (by decide +kernel)
private theorem p120256393 : Nat.Prime 120256393 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (71, 1), (70573, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p70573 .nil)))) (by decide +kernel)
private theorem p1202563931 : Nat.Prime 1202563931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (120256393, 1)]) (.cons p2 (.cons p5 (.cons p120256393 .nil))) (by decide +kernel)
private theorem row8668 : Covered 8668 8669 :=
  one (certified_pair (j:=8668) (d:=249) p1202563433 p1202563931 (by decide +kernel))
private theorem p359701 : Nat.Prime 359701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p109 .nil))))) (by decide +kernel)
private theorem p31653689 : Nat.Prime 31653689 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (359701, 1)]) (.cons p2 (.cons p11 (.cons p359701 .nil))) (by decide +kernel)
private theorem p1202840183 : Nat.Prime 1202840183 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (31653689, 1)]) (.cons p2 (.cons p19 (.cons p31653689 .nil))) (by decide +kernel)
private theorem p1202842061 : Nat.Prime 1202842061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (113, 1), (139, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 (.cons p139 (.cons p547 .nil)))))) (by decide +kernel)
private theorem row8669 : Covered 8669 8670 :=
  one (certified_pair (j:=8669) (d:=939) p1202840183 p1202842061 (by decide +kernel))
private theorem p13367983 : Nat.Prime 13367983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (149, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 (.cons p787 .nil))))) (by decide +kernel)
private theorem p1203118471 : Nat.Prime 1203118471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (13367983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13367983 .nil)))) (by decide +kernel)
private theorem p2784997 : Nat.Prime 2784997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (107, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p241 .nil)))) (by decide +kernel)
private theorem p100259893 : Nat.Prime 100259893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2784997, 1)]) (.cons p2 (.cons p3 (.cons p2784997 .nil))) (by decide +kernel)
private theorem p1203118717 : Nat.Prime 1203118717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (100259893, 1)]) (.cons p2 (.cons p3 (.cons p100259893 .nil))) (by decide +kernel)
private theorem row8670 : Covered 8670 8671 :=
  one (certified_pair (j:=8670) (d:=123) p1203118471 p1203118717 (by decide +kernel))
private theorem p1203396059 : Nat.Prime 1203396059 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (3217, 1), (3529, 1)]) (.cons p2 (.cons p53 (.cons p3217 (.cons p3529 .nil)))) (by decide +kernel)
private theorem p8848501 : Nat.Prime 8848501 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 3), (17, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p347 .nil))))) (by decide +kernel)
private theorem p1203396137 : Nat.Prime 1203396137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (8848501, 1)]) (.cons p2 (.cons p17 (.cons p8848501 .nil))) (by decide +kernel)
private theorem row8671 : Covered 8671 8672 :=
  one (certified_pair (j:=8671) (d:=39) p1203396059 p1203396137 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1203673631 : Nat.Prime 1203673631 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 1), (43, 1), (691, 1), (4051, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p691 (.cons p4051 .nil))))) (by decide +kernel)
private theorem p1203673637 : Nat.Prime 1203673637 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (19, 2), (83, 2)]) (.cons p2 (.cons p11 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem row8672 : Covered 8672 8673 :=
  one (certified_pair (j:=8672) (d:=3) p1203673631 p1203673637 (by decide +kernel))
private theorem p1203950581 : Nat.Prime 1203950581 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 3), (19, 1), (3079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p3079 .nil)))))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p62297 : Nat.Prime 62297 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (599, 1)]) (.cons p2 (.cons p13 (.cons p599 .nil))) (by decide +kernel)
private theorem p1203951823 : Nat.Prime 1203951823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3221, 1), (62297, 1)]) (.cons p2 (.cons p3 (.cons p3221 (.cons p62297 .nil)))) (by decide +kernel)
private theorem row8673 : Covered 8673 8674 :=
  one (certified_pair (j:=8673) (d:=621) p1203950581 p1203951823 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p31690229 : Nat.Prime 31690229 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (401, 1), (859, 1)]) (.cons p2 (.cons p23 (.cons p401 (.cons p859 .nil)))) (by decide +kernel)
private theorem p1204228703 : Nat.Prime 1204228703 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (31690229, 1)]) (.cons p2 (.cons p19 (.cons p31690229 .nil))) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p1204228901 : Nat.Prime 1204228901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (53, 1), (4637, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p4637 .nil))))) (by decide +kernel)
private theorem row8674 : Covered 8674 8675 :=
  one (certified_pair (j:=8674) (d:=99) p1204228703 p1204228901 (by decide +kernel))
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p244619 : Nat.Prime 244619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (11119, 1)]) (.cons p2 (.cons p11 (.cons p11119 .nil))) (by decide +kernel)
private theorem p489239 : Nat.Prime 489239 :=
  certified_prime (a:=7) (f:=[(2, 1), (244619, 1)]) (.cons p2 (.cons p244619 .nil)) (by decide +kernel)
private theorem p1204506419 : Nat.Prime 1204506419 :=
  certified_prime (a:=2) (f:=[(2, 1), (1231, 1), (489239, 1)]) (.cons p2 (.cons p1231 (.cons p489239 .nil))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12109 : Nat.Prime 12109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p1009 .nil))) (by decide +kernel)
private theorem p1204506449 : Nat.Prime 1204506449 :=
  certified_prime (a:=3) (f:=[(2, 4), (6217, 1), (12109, 1)]) (.cons p2 (.cons p6217 (.cons p12109 .nil))) (by decide +kernel)
private theorem row8675 : Covered 8675 8676 :=
  one (certified_pair (j:=8675) (d:=15) p1204506419 p1204506449 (by decide +kernel))
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p1204784089 : Nat.Prime 1204784089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (47, 1), (157, 1), (6803, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p157 (.cons p6803 .nil))))) (by decide +kernel)
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p1204784107 : Nat.Prime 1204784107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7589, 1), (26459, 1)]) (.cons p2 (.cons p3 (.cons p7589 (.cons p26459 .nil)))) (by decide +kernel)
private theorem row8676 : Covered 8676 8677 :=
  one (certified_pair (j:=8676) (d:=9) p1204784089 p1204784107 (by decide +kernel))
private theorem p10042181 : Nat.Prime 10042181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (347, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p120506173 : Nat.Prime 120506173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (10042181, 1)]) (.cons p2 (.cons p3 (.cons p10042181 .nil))) (by decide +kernel)
private theorem p1205061731 : Nat.Prime 1205061731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (120506173, 1)]) (.cons p2 (.cons p5 (.cons p120506173 .nil))) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p649279 : Nat.Prime 649279 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (5153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5153 .nil)))) (by decide +kernel)
private theorem p37658183 : Nat.Prime 37658183 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (649279, 1)]) (.cons p2 (.cons p29 (.cons p649279 .nil))) (by decide +kernel)
private theorem p1205061857 : Nat.Prime 1205061857 :=
  certified_prime (a:=3) (f:=[(2, 5), (37658183, 1)]) (.cons p2 (.cons p37658183 .nil)) (by decide +kernel)
private theorem row8677 : Covered 8677 8678 :=
  one (certified_pair (j:=8677) (d:=63) p1205061731 p1205061857 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p27394079 : Nat.Prime 27394079 :=
  certified_prime (a:=11) (f:=[(2, 1), (3011, 1), (4549, 1)]) (.cons p2 (.cons p3011 (.cons p4549 .nil))) (by decide +kernel)
private theorem p1205339477 : Nat.Prime 1205339477 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (27394079, 1)]) (.cons p2 (.cons p11 (.cons p27394079 .nil))) (by decide +kernel)
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1205339567 : Nat.Prime 1205339567 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (1741, 1), (8443, 1)]) (.cons p2 (.cons p41 (.cons p1741 (.cons p8443 .nil)))) (by decide +kernel)
private theorem row8678 : Covered 8678 8679 :=
  one (certified_pair (j:=8678) (d:=45) p1205339477 p1205339567 (by decide +kernel))
private theorem p20533 : Nat.Prime 20533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p862387 : Nat.Prime 862387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (20533, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p20533 .nil)))) (by decide +kernel)
private theorem p1205617027 : Nat.Prime 1205617027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (233, 1), (862387, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p862387 .nil)))) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1205617537 : Nat.Prime 1205617537 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (137, 1), (7639, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p7639 .nil)))) (by decide +kernel)
private theorem row8679 : Covered 8679 8680 :=
  one (certified_pair (j:=8679) (d:=255) p1205617027 p1205617537 (by decide +kernel))
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p3993029 : Nat.Prime 3993029 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (4517, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p4517 .nil)))) (by decide +kernel)
private theorem p1205894759 : Nat.Prime 1205894759 :=
  certified_prime (a:=11) (f:=[(2, 1), (151, 1), (3993029, 1)]) (.cons p2 (.cons p151 (.cons p3993029 .nil))) (by decide +kernel)
private theorem p301473847 : Nat.Prime 301473847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (211, 1), (26459, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p26459 .nil)))) (by decide +kernel)
private theorem p1205895389 : Nat.Prime 1205895389 :=
  certified_prime (a:=2) (f:=[(2, 2), (301473847, 1)]) (.cons p2 (.cons p301473847 .nil)) (by decide +kernel)
private theorem row8680 : Covered 8680 8681 :=
  one (certified_pair (j:=8680) (d:=315) p1205894759 p1205895389 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p120569 : Nat.Prime 120569 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2153, 1)]) (.cons p2 (.cons p7 (.cons p2153 .nil))) (by decide +kernel)
private theorem p1206172277 : Nat.Prime 1206172277 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (61, 1), (120569, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p120569 .nil)))) (by decide +kernel)
private theorem p54826069 : Nat.Prime 54826069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (61, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p619 .nil))))) (by decide +kernel)
private theorem p1206173519 : Nat.Prime 1206173519 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (54826069, 1)]) (.cons p2 (.cons p11 (.cons p54826069 .nil))) (by decide +kernel)
private theorem row8681 : Covered 8681 8682 :=
  one (certified_pair (j:=8681) (d:=621) p1206172277 p1206173519 (by decide +kernel))
private theorem p268817 : Nat.Prime 268817 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (317, 1)]) (.cons p2 (.cons p53 (.cons p317 .nil))) (by decide +kernel)
private theorem p1206450697 : Nat.Prime 1206450697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (268817, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p268817 .nil))))) (by decide +kernel)
private theorem p13405009 : Nat.Prime 13405009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (193, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p1206450811 : Nat.Prime 1206450811 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 2), (5, 1), (13405009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13405009 .nil)))) (by decide +kernel)
private theorem row8682 : Covered 8682 8683 :=
  one (certified_pair (j:=8682) (d:=57) p1206450697 p1206450811 (by decide +kernel))
private theorem p218531 : Nat.Prime 218531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (13, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1206728183 : Nat.Prime 1206728183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (251, 1), (218531, 1)]) (.cons p2 (.cons p11 (.cons p251 (.cons p218531 .nil)))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p326143 : Nat.Prime 326143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (18119, 1)]) (.cons p2 (.cons p3 (.cons p18119 .nil))) (by decide +kernel)
private theorem p1206729101 : Nat.Prime 1206729101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (37, 1), (326143, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p326143 .nil)))) (by decide +kernel)
private theorem row8683 : Covered 8683 8684 :=
  one (certified_pair (j:=8683) (d:=459) p1206728183 p1206729101 (by decide +kernel))
private theorem p10567 : Nat.Prime 10567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p1246907 : Nat.Prime 1246907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (10567, 1)]) (.cons p2 (.cons p59 (.cons p10567 .nil))) (by decide +kernel)
private theorem p1207005977 : Nat.Prime 1207005977 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (1246907, 1)]) (.cons p2 (.cons p11 (.cons p1246907 .nil))) (by decide +kernel)
private theorem p11093 : Nat.Prime 11093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p47 (.cons p59 .nil))) (by decide +kernel)
private theorem p603503573 : Nat.Prime 603503573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (67, 1), (11093, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p67 (.cons p11093 .nil))))) (by decide +kernel)
private theorem p1207007147 : Nat.Prime 1207007147 :=
  certified_prime (a:=2) (f:=[(2, 1), (603503573, 1)]) (.cons p2 (.cons p603503573 .nil)) (by decide +kernel)
private theorem row8684 : Covered 8684 8685 :=
  one (certified_pair (j:=8684) (d:=585) p1207005977 p1207007147 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p74441 : Nat.Prime 74441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p1861 .nil))) (by decide +kernel)
private theorem p1207284139 : Nat.Prime 1207284139 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (17, 1), (53, 1), (74441, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p74441 .nil))))) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p1207284889 : Nat.Prime 1207284889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2311, 1), (21767, 1)]) (.cons p2 (.cons p3 (.cons p2311 (.cons p21767 .nil)))) (by decide +kernel)
private theorem row8685 : Covered 8685 8686 :=
  one (certified_pair (j:=8685) (d:=375) p1207284139 p1207284889 (by decide +kernel))
private theorem p9738401 : Nat.Prime 9738401 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 2), (7, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p47 .nil))))) (by decide +kernel)
private theorem p19476803 : Nat.Prime 19476803 :=
  certified_prime (a:=2) (f:=[(2, 1), (9738401, 1)]) (.cons p2 (.cons p9738401 .nil)) (by decide +kernel)
private theorem p1207561787 : Nat.Prime 1207561787 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (19476803, 1)]) (.cons p2 (.cons p31 (.cons p19476803 .nil))) (by decide +kernel)
private theorem p150945401 : Nat.Prime 150945401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (113, 1), (6679, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p6679 .nil)))) (by decide +kernel)
private theorem p1207563209 : Nat.Prime 1207563209 :=
  certified_prime (a:=3) (f:=[(2, 3), (150945401, 1)]) (.cons p2 (.cons p150945401 .nil)) (by decide +kernel)
private theorem row8686 : Covered 8686 8687 :=
  one (certified_pair (j:=8686) (d:=711) p1207561787 p1207563209 (by decide +kernel))
private theorem p150980051 : Nat.Prime 150980051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (23, 1), (10099, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p10099 .nil))))) (by decide +kernel)
private theorem p1207840409 : Nat.Prime 1207840409 :=
  certified_prime (a:=3) (f:=[(2, 3), (150980051, 1)]) (.cons p2 (.cons p150980051 .nil)) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p5979409 : Nat.Prime 5979409 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (43, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2897 .nil)))) (by decide +kernel)
private theorem p1207840619 : Nat.Prime 1207840619 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (5979409, 1)]) (.cons p2 (.cons p101 (.cons p5979409 .nil))) (by decide +kernel)
private theorem row8687 : Covered 8687 8688 :=
  one (certified_pair (j:=8687) (d:=105) p1207840409 p1207840619 (by decide +kernel))
private theorem p201353071 : Nat.Prime 201353071 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (61, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p61 (.cons p5791 .nil)))))) (by decide +kernel)
private theorem p1208118427 : Nat.Prime 1208118427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (201353071, 1)]) (.cons p2 (.cons p3 (.cons p201353071 .nil))) (by decide +kernel)
private theorem p171803 : Nat.Prime 171803 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1208118697 : Nat.Prime 1208118697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (293, 1), (171803, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p171803 .nil)))) (by decide +kernel)
private theorem row8688 : Covered 8688 8689 :=
  one (certified_pair (j:=8688) (d:=135) p1208118427 p1208118697 (by decide +kernel))
private theorem p53149 : Nat.Prime 53149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (43, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1488173 : Nat.Prime 1488173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53149, 1)]) (.cons p2 (.cons p7 (.cons p53149 .nil))) (by decide +kernel)
private theorem p1208396477 : Nat.Prime 1208396477 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (29, 1), (1488173, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1488173 .nil)))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p302099201 : Nat.Prime 302099201 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 2), (13, 1), (3631, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3631 .nil)))) (by decide +kernel)
private theorem p604198403 : Nat.Prime 604198403 :=
  certified_prime (a:=2) (f:=[(2, 1), (302099201, 1)]) (.cons p2 (.cons p302099201 .nil)) (by decide +kernel)
private theorem p1208396807 : Nat.Prime 1208396807 :=
  certified_prime (a:=5) (f:=[(2, 1), (604198403, 1)]) (.cons p2 (.cons p604198403 .nil)) (by decide +kernel)
private theorem row8689 : Covered 8689 8690 :=
  one (certified_pair (j:=8689) (d:=165) p1208396477 p1208396807 (by decide +kernel))
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p29983 : Nat.Prime 29983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p263 .nil)))) (by decide +kernel)
private theorem p1208674697 : Nat.Prime 1208674697 :=
  certified_prime (a:=3) (f:=[(2, 3), (5039, 1), (29983, 1)]) (.cons p2 (.cons p5039 (.cons p29983 .nil))) (by decide +kernel)
private theorem p1208674811 : Nat.Prime 1208674811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (293, 1), (1901, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p293 (.cons p1901 .nil)))))) (by decide +kernel)
private theorem row8690 : Covered 8690 8691 :=
  one (certified_pair (j:=8690) (d:=57) p1208674697 p1208674811 (by decide +kernel))
private theorem p62731 : Nat.Prime 62731 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1380083 : Nat.Prime 1380083 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (62731, 1)]) (.cons p2 (.cons p11 (.cons p62731 .nil))) (by decide +kernel)
private theorem p1208952709 : Nat.Prime 1208952709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (1380083, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1380083 .nil)))) (by decide +kernel)
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p43613 : Nat.Prime 43613 :=
  certified_prime (a:=2) (f:=[(2, 2), (10903, 1)]) (.cons p2 (.cons p10903 .nil)) (by decide +kernel)
private theorem p1831747 : Nat.Prime 1831747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (43613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43613 .nil)))) (by decide +kernel)
private theorem p18317471 : Nat.Prime 18317471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1831747, 1)]) (.cons p2 (.cons p5 (.cons p1831747 .nil))) (by decide +kernel)
private theorem p1208953087 : Nat.Prime 1208953087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (18317471, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p18317471 .nil)))) (by decide +kernel)
private theorem row8691 : Covered 8691 8692 :=
  one (certified_pair (j:=8691) (d:=189) p1208952709 p1208953087 (by decide +kernel))
private theorem p12211 : Nat.Prime 12211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1209230909 : Nat.Prime 1209230909 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1303, 1), (12211, 1)]) (.cons p2 (.cons p19 (.cons p1303 (.cons p12211 .nil)))) (by decide +kernel)
private theorem p423697 : Nat.Prime 423697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p97 .nil))))) (by decide +kernel)
private theorem p1209231239 : Nat.Prime 1209231239 :=
  certified_prime (a:=13) (f:=[(2, 1), (1427, 1), (423697, 1)]) (.cons p2 (.cons p1427 (.cons p423697 .nil))) (by decide +kernel)
private theorem row8692 : Covered 8692 8693 :=
  one (certified_pair (j:=8692) (d:=165) p1209230909 p1209231239 (by decide +kernel))
private theorem p604754483 : Nat.Prime 604754483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5209, 1), (58049, 1)]) (.cons p2 (.cons p5209 (.cons p58049 .nil))) (by decide +kernel)
private theorem p1209508967 : Nat.Prime 1209508967 :=
  certified_prime (a:=5) (f:=[(2, 1), (604754483, 1)]) (.cons p2 (.cons p604754483 .nil)) (by decide +kernel)
private theorem p100927 : Nat.Prime 100927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2825957 : Nat.Prime 2825957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (100927, 1)]) (.cons p2 (.cons p7 (.cons p100927 .nil))) (by decide +kernel)
private theorem p1209509597 : Nat.Prime 1209509597 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (2825957, 1)]) (.cons p2 (.cons p107 (.cons p2825957 .nil))) (by decide +kernel)
private theorem row8693 : Covered 8693 8694 :=
  one (certified_pair (j:=8693) (d:=315) p1209508967 p1209509597 (by decide +kernel))
private theorem p1371641 : Nat.Prime 1371641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p647 .nil)))) (by decide +kernel)
private theorem p1209787363 : Nat.Prime 1209787363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (1371641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1371641 .nil)))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p28319 : Nat.Prime 28319 :=
  certified_prime (a:=7) (f:=[(2, 1), (14159, 1)]) (.cons p2 (.cons p14159 .nil)) (by decide +kernel)
private theorem p1209787681 : Nat.Prime 1209787681 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (89, 1), (28319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p28319 .nil))))) (by decide +kernel)
private theorem row8694 : Covered 8694 8695 :=
  one (certified_pair (j:=8694) (d:=159) p1209787363 p1209787681 (by decide +kernel))
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p6648713 : Nat.Prime 6648713 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 3), (2423, 1)]) (.cons p2 (.cons p7 (.cons p2423 .nil))) (by decide +kernel)
private theorem p1210065767 : Nat.Prime 1210065767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (6648713, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p6648713 .nil)))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p251051 : Nat.Prime 251051 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (5021, 1)]) (.cons p2 (.cons p5 (.cons p5021 .nil))) (by decide +kernel)
private theorem p1210065821 : Nat.Prime 1210065821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (241, 1), (251051, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p251051 .nil)))) (by decide +kernel)
private theorem row8695 : Covered 8695 8696 :=
  one (certified_pair (j:=8695) (d:=27) p1210065767 p1210065821 (by decide +kernel))
private theorem p16411 : Nat.Prime 16411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p547 .nil)))) (by decide +kernel)
private theorem p302586019 : Nat.Prime 302586019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (439, 1), (16411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 (.cons p16411 .nil))))) (by decide +kernel)
private theorem p1210344077 : Nat.Prime 1210344077 :=
  certified_prime (a:=2) (f:=[(2, 2), (302586019, 1)]) (.cons p2 (.cons p302586019 .nil)) (by decide +kernel)
private theorem p31851161 : Nat.Prime 31851161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (191, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 (.cons p379 .nil))))) (by decide +kernel)
private theorem p1210344119 : Nat.Prime 1210344119 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (31851161, 1)]) (.cons p2 (.cons p19 (.cons p31851161 .nil))) (by decide +kernel)
private theorem row8696 : Covered 8696 8697 :=
  one (certified_pair (j:=8696) (d:=21) p1210344077 p1210344119 (by decide +kernel))
private theorem p8407099 : Nat.Prime 8407099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p967 .nil))))) (by decide +kernel)
private theorem p100885189 : Nat.Prime 100885189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8407099, 1)]) (.cons p2 (.cons p3 (.cons p8407099 .nil))) (by decide +kernel)
private theorem p1210622269 : Nat.Prime 1210622269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (100885189, 1)]) (.cons p2 (.cons p3 (.cons p100885189 .nil))) (by decide +kernel)
private theorem p1210622599 : Nat.Prime 1210622599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 12), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem row8697 : Covered 8697 8698 :=
  one (certified_pair (j:=8697) (d:=165) p1210622269 p1210622599 (by decide +kernel))
private theorem p16703 : Nat.Prime 16703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p151362587 : Nat.Prime 151362587 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (197, 1), (16703, 1)]) (.cons p2 (.cons p23 (.cons p197 (.cons p16703 .nil)))) (by decide +kernel)
private theorem p1210900697 : Nat.Prime 1210900697 :=
  certified_prime (a:=3) (f:=[(2, 3), (151362587, 1)]) (.cons p2 (.cons p151362587 .nil)) (by decide +kernel)
private theorem p1162093 : Nat.Prime 1162093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (113, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p857 .nil)))) (by decide +kernel)
private theorem p1210900907 : Nat.Prime 1210900907 :=
  certified_prime (a:=2) (f:=[(2, 1), (521, 1), (1162093, 1)]) (.cons p2 (.cons p521 (.cons p1162093 .nil))) (by decide +kernel)
private theorem row8698 : Covered 8698 8699 :=
  one (certified_pair (j:=8698) (d:=105) p1210900697 p1210900907 (by decide +kernel))
private theorem p60558959 : Nat.Prime 60558959 :=
  certified_prime (a:=13) (f:=[(2, 1), (83, 1), (491, 1), (743, 1)]) (.cons p2 (.cons p83 (.cons p491 (.cons p743 .nil)))) (by decide +kernel)
private theorem p1211179181 : Nat.Prime 1211179181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (60558959, 1)]) (.cons p2 (.cons p5 (.cons p60558959 .nil))) (by decide +kernel)
private theorem p55053601 : Nat.Prime 55053601 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 2), (7, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p1211179223 : Nat.Prime 1211179223 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (55053601, 1)]) (.cons p2 (.cons p11 (.cons p55053601 .nil))) (by decide +kernel)
private theorem row8699 : Covered 8699 8700 :=
  one (certified_pair (j:=8699) (d:=21) p1211179181 p1211179223 (by decide +kernel))
private theorem p95873 : Nat.Prime 95873 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p191747 : Nat.Prime 191747 :=
  certified_prime (a:=2) (f:=[(2, 1), (95873, 1)]) (.cons p2 (.cons p95873 .nil)) (by decide +kernel)
private theorem p1211457547 : Nat.Prime 1211457547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (13, 1), (191747, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p191747 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p917771 : Nat.Prime 917771 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (1873, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p1211457721 : Nat.Prime 1211457721 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (917771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p917771 .nil))))) (by decide +kernel)
private theorem row8700 : Covered 8700 8701 :=
  one (certified_pair (j:=8700) (d:=87) p1211457547 p1211457721 (by decide +kernel))
private theorem p521401 : Nat.Prime 521401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p86552567 : Nat.Prime 86552567 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (521401, 1)]) (.cons p2 (.cons p83 (.cons p521401 .nil))) (by decide +kernel)
private theorem p1211735939 : Nat.Prime 1211735939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (86552567, 1)]) (.cons p2 (.cons p7 (.cons p86552567 .nil))) (by decide +kernel)
private theorem p228113 : Nat.Prime 228113 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (269, 1)]) (.cons p2 (.cons p53 (.cons p269 .nil))) (by decide +kernel)
private theorem p1211736257 : Nat.Prime 1211736257 :=
  certified_prime (a:=3) (f:=[(2, 6), (83, 1), (228113, 1)]) (.cons p2 (.cons p83 (.cons p228113 .nil))) (by decide +kernel)
private theorem row8701 : Covered 8701 8702 :=
  one (certified_pair (j:=8701) (d:=159) p1211735939 p1211736257 (by decide +kernel))
private theorem p1212014561 : Nat.Prime 1212014561 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (19, 1), (229, 1), (1741, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p229 (.cons p1741 .nil))))) (by decide +kernel)
private theorem p1149919 : Nat.Prime 1149919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p1212014627 : Nat.Prime 1212014627 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (1149919, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p1149919 .nil)))) (by decide +kernel)
private theorem row8702 : Covered 8702 8703 :=
  one (certified_pair (j:=8702) (d:=33) p1212014561 p1212014627 (by decide +kernel))
private theorem p184351 : Nat.Prime 184351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p1212292177 : Nat.Prime 1212292177 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (137, 1), (184351, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p184351 .nil)))) (by decide +kernel)
private theorem p51203 : Nat.Prime 51203 :=
  certified_prime (a:=2) (f:=[(2, 1), (25601, 1)]) (.cons p2 (.cons p25601 .nil)) (by decide +kernel)
private theorem p102407 : Nat.Prime 102407 :=
  certified_prime (a:=5) (f:=[(2, 1), (51203, 1)]) (.cons p2 (.cons p51203 .nil)) (by decide +kernel)
private theorem p1212294067 : Nat.Prime 1212294067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1973, 1), (102407, 1)]) (.cons p2 (.cons p3 (.cons p1973 (.cons p102407 .nil)))) (by decide +kernel)
private theorem row8703 : Covered 8703 8704 :=
  one (certified_pair (j:=8703) (d:=945) p1212292177 p1212294067 (by decide +kernel))

theorem block8192 : Covered 8192 8704 :=
  (join (join (join (join (join (join (join (join (join row8192 row8193) (join row8194 row8195)) (join (join row8196 row8197) (join row8198 row8199))) (join (join (join row8200 row8201) (join row8202 row8203)) (join (join row8204 row8205) (join row8206 row8207)))) (join (join (join (join row8208 row8209) (join row8210 row8211)) (join (join row8212 row8213) (join row8214 row8215))) (join (join (join row8216 row8217) (join row8218 row8219)) (join (join row8220 row8221) (join row8222 row8223))))) (join (join (join (join (join row8224 row8225) (join row8226 row8227)) (join (join row8228 row8229) (join row8230 row8231))) (join (join (join row8232 row8233) (join row8234 row8235)) (join (join row8236 row8237) (join row8238 row8239)))) (join (join (join (join row8240 row8241) (join row8242 row8243)) (join (join row8244 row8245) (join row8246 row8247))) (join (join (join row8248 row8249) (join row8250 row8251)) (join (join row8252 row8253) (join row8254 row8255)))))) (join (join (join (join (join (join row8256 row8257) (join row8258 row8259)) (join (join row8260 row8261) (join row8262 row8263))) (join (join (join row8264 row8265) (join row8266 row8267)) (join (join row8268 row8269) (join row8270 row8271)))) (join (join (join (join row8272 row8273) (join row8274 row8275)) (join (join row8276 row8277) (join row8278 row8279))) (join (join (join row8280 row8281) (join row8282 row8283)) (join (join row8284 row8285) (join row8286 row8287))))) (join (join (join (join (join row8288 row8289) (join row8290 row8291)) (join (join row8292 row8293) (join row8294 row8295))) (join (join (join row8296 row8297) (join row8298 row8299)) (join (join row8300 row8301) (join row8302 row8303)))) (join (join (join (join row8304 row8305) (join row8306 row8307)) (join (join row8308 row8309) (join row8310 row8311))) (join (join (join row8312 row8313) (join row8314 row8315)) (join (join row8316 row8317) (join row8318 row8319))))))) (join (join (join (join (join (join (join row8320 row8321) (join row8322 row8323)) (join (join row8324 row8325) (join row8326 row8327))) (join (join (join row8328 row8329) (join row8330 row8331)) (join (join row8332 row8333) (join row8334 row8335)))) (join (join (join (join row8336 row8337) (join row8338 row8339)) (join (join row8340 row8341) (join row8342 row8343))) (join (join (join row8344 row8345) (join row8346 row8347)) (join (join row8348 row8349) (join row8350 row8351))))) (join (join (join (join (join row8352 row8353) (join row8354 row8355)) (join (join row8356 row8357) (join row8358 row8359))) (join (join (join row8360 row8361) (join row8362 row8363)) (join (join row8364 row8365) (join row8366 row8367)))) (join (join (join (join row8368 row8369) (join row8370 row8371)) (join (join row8372 row8373) (join row8374 row8375))) (join (join (join row8376 row8377) (join row8378 row8379)) (join (join row8380 row8381) (join row8382 row8383)))))) (join (join (join (join (join (join row8384 row8385) (join row8386 row8387)) (join (join row8388 row8389) (join row8390 row8391))) (join (join (join row8392 row8393) (join row8394 row8395)) (join (join row8396 row8397) (join row8398 row8399)))) (join (join (join (join row8400 row8401) (join row8402 row8403)) (join (join row8404 row8405) (join row8406 row8407))) (join (join (join row8408 row8409) (join row8410 row8411)) (join (join row8412 row8413) (join row8414 row8415))))) (join (join (join (join (join row8416 row8417) (join row8418 row8419)) (join (join row8420 row8421) (join row8422 row8423))) (join (join (join row8424 row8425) (join row8426 row8427)) (join (join row8428 row8429) (join row8430 row8431)))) (join (join (join (join row8432 row8433) (join row8434 row8435)) (join (join row8436 row8437) (join row8438 row8439))) (join (join (join row8440 row8441) (join row8442 row8443)) (join (join row8444 row8445) (join row8446 row8447)))))))) (join (join (join (join (join (join (join (join row8448 row8449) (join row8450 row8451)) (join (join row8452 row8453) (join row8454 row8455))) (join (join (join row8456 row8457) (join row8458 row8459)) (join (join row8460 row8461) (join row8462 row8463)))) (join (join (join (join row8464 row8465) (join row8466 row8467)) (join (join row8468 row8469) (join row8470 row8471))) (join (join (join row8472 row8473) (join row8474 row8475)) (join (join row8476 row8477) (join row8478 row8479))))) (join (join (join (join (join row8480 row8481) (join row8482 row8483)) (join (join row8484 row8485) (join row8486 row8487))) (join (join (join row8488 row8489) (join row8490 row8491)) (join (join row8492 row8493) (join row8494 row8495)))) (join (join (join (join row8496 row8497) (join row8498 row8499)) (join (join row8500 row8501) (join row8502 row8503))) (join (join (join row8504 row8505) (join row8506 row8507)) (join (join row8508 row8509) (join row8510 row8511)))))) (join (join (join (join (join (join row8512 row8513) (join row8514 row8515)) (join (join row8516 row8517) (join row8518 row8519))) (join (join (join row8520 row8521) (join row8522 row8523)) (join (join row8524 row8525) (join row8526 row8527)))) (join (join (join (join row8528 row8529) (join row8530 row8531)) (join (join row8532 row8533) (join row8534 row8535))) (join (join (join row8536 row8537) (join row8538 row8539)) (join (join row8540 row8541) (join row8542 row8543))))) (join (join (join (join (join row8544 row8545) (join row8546 row8547)) (join (join row8548 row8549) (join row8550 row8551))) (join (join (join row8552 row8553) (join row8554 row8555)) (join (join row8556 row8557) (join row8558 row8559)))) (join (join (join (join row8560 row8561) (join row8562 row8563)) (join (join row8564 row8565) (join row8566 row8567))) (join (join (join row8568 row8569) (join row8570 row8571)) (join (join row8572 row8573) (join row8574 row8575))))))) (join (join (join (join (join (join (join row8576 row8577) (join row8578 row8579)) (join (join row8580 row8581) (join row8582 row8583))) (join (join (join row8584 row8585) (join row8586 row8587)) (join (join row8588 row8589) (join row8590 row8591)))) (join (join (join (join row8592 row8593) (join row8594 row8595)) (join (join row8596 row8597) (join row8598 row8599))) (join (join (join row8600 row8601) (join row8602 row8603)) (join (join row8604 row8605) (join row8606 row8607))))) (join (join (join (join (join row8608 row8609) (join row8610 row8611)) (join (join row8612 row8613) (join row8614 row8615))) (join (join (join row8616 row8617) (join row8618 row8619)) (join (join row8620 row8621) (join row8622 row8623)))) (join (join (join (join row8624 row8625) (join row8626 row8627)) (join (join row8628 row8629) (join row8630 row8631))) (join (join (join row8632 row8633) (join row8634 row8635)) (join (join row8636 row8637) (join row8638 row8639)))))) (join (join (join (join (join (join row8640 row8641) (join row8642 row8643)) (join (join row8644 row8645) (join row8646 row8647))) (join (join (join row8648 row8649) (join row8650 row8651)) (join (join row8652 row8653) (join row8654 row8655)))) (join (join (join (join row8656 row8657) (join row8658 row8659)) (join (join row8660 row8661) (join row8662 row8663))) (join (join (join row8664 row8665) (join row8666 row8667)) (join (join row8668 row8669) (join row8670 row8671))))) (join (join (join (join (join row8672 row8673) (join row8674 row8675)) (join (join row8676 row8677) (join row8678 row8679))) (join (join (join row8680 row8681) (join row8682 row8683)) (join (join row8684 row8685) (join row8686 row8687)))) (join (join (join (join row8688 row8689) (join row8690 row8691)) (join (join row8692 row8693) (join row8694 row8695))) (join (join (join row8696 row8697) (join row8698 row8699)) (join (join row8700 row8701) (join row8702 row8703)))))))))

end Erdos470PrimePairs.Finite
