module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p186157 : Nat.Prime 186157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (5171, 1)]) (.cons p2 (.cons p3 (.cons p5171 .nil))) (by decide +kernel)
private theorem p3289021877 : Nat.Prime 3289021877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (631, 1), (186157, 1)]) (.cons p2 (.cons p7 (.cons p631 (.cons p186157 .nil)))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p16529 : Nat.Prime 16529 :=
  certified_prime (a:=3) (f:=[(2, 4), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p198349 : Nat.Prime 198349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (16529, 1)]) (.cons p2 (.cons p3 (.cons p16529 .nil))) (by decide +kernel)
private theorem p3289023119 : Nat.Prime 3289023119 :=
  certified_prime (a:=7) (f:=[(2, 1), (8291, 1), (198349, 1)]) (.cons p2 (.cons p8291 (.cons p198349 .nil))) (by decide +kernel)
private theorem row14336 : Covered 14336 14337 :=
  one (certified_pair (j:=14336) (d:=621) p3289021877 p3289023119 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p39659 : Nat.Prime 39659 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (251, 1)]) (.cons p2 (.cons p79 (.cons p251 .nil))) (by decide +kernel)
private theorem p713863 : Nat.Prime 713863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (39659, 1)]) (.cons p2 (.cons p3 (.cons p39659 .nil))) (by decide +kernel)
private theorem p8566357 : Nat.Prime 8566357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (713863, 1)]) (.cons p2 (.cons p3 (.cons p713863 .nil))) (by decide +kernel)
private theorem p3289481089 : Nat.Prime 3289481089 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (8566357, 1)]) (.cons p2 (.cons p3 (.cons p8566357 .nil))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p3289481539 : Nat.Prime 3289481539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (1721, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1721 (.cons p2677 .nil)))))) (by decide +kernel)
private theorem row14337 : Covered 14337 14338 :=
  one (certified_pair (j:=14337) (d:=225) p3289481089 p3289481539 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p27011 : Nat.Prime 27011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p328993981 : Nat.Prime 328993981 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (27011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p27011 .nil)))))) (by decide +kernel)
private theorem p3289939811 : Nat.Prime 3289939811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (328993981, 1)]) (.cons p2 (.cons p5 (.cons p328993981 .nil))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p102810641 : Nat.Prime 102810641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (997, 1), (1289, 1)]) (.cons p2 (.cons p5 (.cons p997 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p3289940513 : Nat.Prime 3289940513 :=
  certified_prime (a:=3) (f:=[(2, 5), (102810641, 1)]) (.cons p2 (.cons p102810641 .nil)) (by decide +kernel)
private theorem row14338 : Covered 14338 14339 :=
  one (certified_pair (j:=14338) (d:=351) p3289939811 p3289940513 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p238573 : Nat.Prime 238573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (47, 2)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3290398817 : Nat.Prime 3290398817 :=
  certified_prime (a:=3) (f:=[(2, 5), (431, 1), (238573, 1)]) (.cons p2 (.cons p431 (.cons p238573 .nil))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p44887 : Nat.Prime 44887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7481, 1)]) (.cons p2 (.cons p3 (.cons p7481 .nil))) (by decide +kernel)
private theorem p1256837 : Nat.Prime 1256837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (44887, 1)]) (.cons p2 (.cons p7 (.cons p44887 .nil))) (by decide +kernel)
private theorem p3290399267 : Nat.Prime 3290399267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (1256837, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p1256837 .nil))))) (by decide +kernel)
private theorem row14339 : Covered 14339 14340 :=
  one (certified_pair (j:=14339) (d:=225) p3290398817 p3290399267 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p25349 : Nat.Prime 25349 :=
  certified_prime (a:=2) (f:=[(2, 2), (6337, 1)]) (.cons p2 (.cons p6337 .nil)) (by decide +kernel)
private theorem p3290857879 : Nat.Prime 3290857879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (281, 1), (25349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p281 (.cons p25349 .nil)))))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p3290858029 : Nat.Prime 3290858029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 2), (67, 1), (4721, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 (.cons p4721 .nil))))) (by decide +kernel)
private theorem row14340 : Covered 14340 14341 :=
  one (certified_pair (j:=14340) (d:=75) p3290857879 p3290858029 (by decide +kernel))
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p28393 : Nat.Prime 28393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p10221481 : Nat.Prime 10221481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (28393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p28393 .nil)))) (by decide +kernel)
private theorem p3291316883 : Nat.Prime 3291316883 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (10221481, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p10221481 .nil)))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3291316913 : Nat.Prime 3291316913 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 3), (109, 1), (859, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p859 .nil)))) (by decide +kernel)
private theorem row14341 : Covered 14341 14342 :=
  one (certified_pair (j:=14341) (d:=15) p3291316883 p3291316913 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p27271 : Nat.Prime 27271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p60353 : Nat.Prime 60353 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (41, 1)]) (.cons p2 (.cons p23 (.cons p41 .nil))) (by decide +kernel)
private theorem p3291773327 : Nat.Prime 3291773327 :=
  certified_prime (a:=5) (f:=[(2, 1), (27271, 1), (60353, 1)]) (.cons p2 (.cons p27271 (.cons p60353 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p9323 : Nat.Prime 9323 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p242399 : Nat.Prime 242399 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (9323, 1)]) (.cons p2 (.cons p13 (.cons p9323 .nil))) (by decide +kernel)
private theorem p3291778421 : Nat.Prime 3291778421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (97, 1), (242399, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p242399 .nil))))) (by decide +kernel)
private theorem row14342 : Covered 14342 14343 :=
  one (certified_pair (j:=14342) (d:=2547) p3291773327 p3291778421 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p3292234381 : Nat.Prime 3292234381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (47, 1), (101, 1), (3853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p101 (.cons p3853 .nil)))))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8963 : Nat.Prime 8963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4481, 1)]) (.cons p2 (.cons p4481 .nil)) (by decide +kernel)
private theorem p3292235383 : Nat.Prime 3292235383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (2111, 1), (8963, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2111 (.cons p8963 .nil))))) (by decide +kernel)
private theorem row14343 : Covered 14343 14344 :=
  one (certified_pair (j:=14343) (d:=501) p3292234381 p3292235383 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p3292693541 : Nat.Prime 3292693541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (1997, 1), (4339, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1997 (.cons p4339 .nil))))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p32713 : Nat.Prime 32713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3292694303 : Nat.Prime 3292694303 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (853, 1), (32713, 1)]) (.cons p2 (.cons p59 (.cons p853 (.cons p32713 .nil)))) (by decide +kernel)
private theorem row14344 : Covered 14344 14345 :=
  one (certified_pair (j:=14344) (d:=381) p3292693541 p3292694303 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1265623 : Nat.Prime 1265623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (5701, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p5701 .nil)))) (by decide +kernel)
private theorem p3293151047 : Nat.Prime 3293151047 :=
  certified_prime (a:=5) (f:=[(2, 1), (1301, 1), (1265623, 1)]) (.cons p2 (.cons p1301 (.cons p1265623 .nil))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p99371 : Nat.Prime 99371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p523 .nil)))) (by decide +kernel)
private theorem p3293154941 : Nat.Prime 3293154941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1657, 1), (99371, 1)]) (.cons p2 (.cons p5 (.cons p1657 (.cons p99371 .nil)))) (by decide +kernel)
private theorem row14345 : Covered 14345 14346 :=
  one (certified_pair (j:=14345) (d:=1947) p3293151047 p3293154941 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3293611747 : Nat.Prime 3293611747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (2687, 1), (4751, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2687 (.cons p4751 .nil))))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p4901209 : Nat.Prime 4901209 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (13, 1), (23, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p683 .nil))))) (by decide +kernel)
private theorem p3293612449 : Nat.Prime 3293612449 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (4901209, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4901209 .nil)))) (by decide +kernel)
private theorem row14346 : Covered 14346 14347 :=
  one (certified_pair (j:=14346) (d:=351) p3293611747 p3293612449 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3294071141 : Nat.Prime 3294071141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (47, 1), (149, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p47 (.cons p149 (.cons p811 .nil)))))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p108379 : Nat.Prime 108379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p3294071327 : Nat.Prime 3294071327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (167, 1), (108379, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p167 (.cons p108379 .nil))))) (by decide +kernel)
private theorem row14347 : Covered 14347 14348 :=
  one (certified_pair (j:=14347) (d:=93) p3294071141 p3294071327 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p20771 : Nat.Prime 20771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3294529853 : Nat.Prime 3294529853 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2087, 1), (20771, 1)]) (.cons p2 (.cons p19 (.cons p2087 (.cons p20771 .nil)))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p9643 : Nat.Prime 9643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p3294530951 : Nat.Prime 3294530951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (6833, 1), (9643, 1)]) (.cons p2 (.cons p5 (.cons p6833 (.cons p9643 .nil)))) (by decide +kernel)
private theorem row14348 : Covered 14348 14349 :=
  one (certified_pair (j:=14348) (d:=549) p3294529853 p3294530951 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p151703 : Nat.Prime 151703 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (751, 1)]) (.cons p2 (.cons p101 (.cons p751 .nil))) (by decide +kernel)
private theorem p3294989161 : Nat.Prime 3294989161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (181, 1), (151703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p151703 .nil))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2346859 : Nat.Prime 2346859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (241, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p541 .nil)))) (by decide +kernel)
private theorem p549165007 : Nat.Prime 549165007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (2346859, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2346859 .nil)))) (by decide +kernel)
private theorem p3294990043 : Nat.Prime 3294990043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (549165007, 1)]) (.cons p2 (.cons p3 (.cons p549165007 .nil))) (by decide +kernel)
private theorem row14349 : Covered 14349 14350 :=
  one (certified_pair (j:=14349) (d:=441) p3294989161 p3294990043 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p329544751 : Nat.Prime 329544751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (89, 1), (4937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p4937 .nil))))) (by decide +kernel)
private theorem p3295447511 : Nat.Prime 3295447511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (329544751, 1)]) (.cons p2 (.cons p5 (.cons p329544751 .nil))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p88807 : Nat.Prime 88807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3295450157 : Nat.Prime 3295450157 :=
  certified_prime (a:=2) (f:=[(2, 2), (9277, 1), (88807, 1)]) (.cons p2 (.cons p9277 (.cons p88807 .nil))) (by decide +kernel)
private theorem row14350 : Covered 14350 14351 :=
  one (certified_pair (j:=14350) (d:=1323) p3295447511 p3295450157 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p11821 : Nat.Prime 11821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p139409 : Nat.Prime 139409 :=
  certified_prime (a:=3) (f:=[(2, 4), (8713, 1)]) (.cons p2 (.cons p8713 .nil)) (by decide +kernel)
private theorem p3295907579 : Nat.Prime 3295907579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11821, 1), (139409, 1)]) (.cons p2 (.cons p11821 (.cons p139409 .nil))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p411577 : Nat.Prime 411577 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p3295908617 : Nat.Prime 3295908617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1), (411577, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p411577 .nil))))) (by decide +kernel)
private theorem row14351 : Covered 14351 14352 :=
  one (certified_pair (j:=14351) (d:=519) p3295907579 p3295908617 (by decide +kernel))
private theorem p109878913 : Nat.Prime 109878913 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 2), (11, 1), (13, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p23 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p3296367391 : Nat.Prime 3296367391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109878913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109878913 .nil)))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p3296367397 : Nat.Prime 3296367397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (1367, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1367 .nil)))) (by decide +kernel)
private theorem row14352 : Covered 14352 14353 :=
  one (certified_pair (j:=14352) (d:=3) p3296367391 p3296367397 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p74927873 : Nat.Prime 74927873 :=
  certified_prime (a:=3) (f:=[(2, 8), (487, 1), (601, 1)]) (.cons p2 (.cons p487 (.cons p601 .nil))) (by decide +kernel)
private theorem p3296826413 : Nat.Prime 3296826413 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (74927873, 1)]) (.cons p2 (.cons p11 (.cons p74927873 .nil))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3296827031 : Nat.Prime 3296827031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (199, 1), (311, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 (.cons p311 (.cons p761 .nil)))))) (by decide +kernel)
private theorem row14353 : Covered 14353 14354 :=
  one (certified_pair (j:=14353) (d:=309) p3296826413 p3296827031 (by decide +kernel))
private theorem p21169 : Nat.Prime 21169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1270141 : Nat.Prime 1270141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (21169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21169 .nil)))) (by decide +kernel)
private theorem p3297286037 : Nat.Prime 3297286037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (1270141, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p1270141 .nil)))) (by decide +kernel)
private theorem p74938321 : Nat.Prime 74938321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (29, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p1648643063 : Nat.Prime 1648643063 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (74938321, 1)]) (.cons p2 (.cons p11 (.cons p74938321 .nil))) (by decide +kernel)
private theorem p3297286127 : Nat.Prime 3297286127 :=
  certified_prime (a:=5) (f:=[(2, 1), (1648643063, 1)]) (.cons p2 (.cons p1648643063 .nil)) (by decide +kernel)
private theorem row14354 : Covered 14354 14355 :=
  one (certified_pair (j:=14354) (d:=45) p3297286037 p3297286127 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p4907359 : Nat.Prime 4907359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4783 .nil)))) (by decide +kernel)
private theorem p19629437 : Nat.Prime 19629437 :=
  certified_prime (a:=2) (f:=[(2, 2), (4907359, 1)]) (.cons p2 (.cons p4907359 .nil)) (by decide +kernel)
private theorem p3297745417 : Nat.Prime 3297745417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19629437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19629437 .nil)))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p19979 : Nat.Prime 19979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1427, 1)]) (.cons p2 (.cons p7 (.cons p1427 .nil))) (by decide +kernel)
private theorem p279707 : Nat.Prime 279707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19979, 1)]) (.cons p2 (.cons p7 (.cons p19979 .nil))) (by decide +kernel)
private theorem p3297745531 : Nat.Prime 3297745531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (131, 1), (279707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p279707 .nil))))) (by decide +kernel)
private theorem row14355 : Covered 14355 14356 :=
  one (certified_pair (j:=14355) (d:=57) p3297745417 p3297745531 (by decide +kernel))
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p463231 : Nat.Prime 463231 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (5147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5147 .nil)))) (by decide +kernel)
private theorem p824551181 : Nat.Prime 824551181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (463231, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p463231 .nil)))) (by decide +kernel)
private theorem p1649102363 : Nat.Prime 1649102363 :=
  certified_prime (a:=2) (f:=[(2, 1), (824551181, 1)]) (.cons p2 (.cons p824551181 .nil)) (by decide +kernel)
private theorem p3298204727 : Nat.Prime 3298204727 :=
  certified_prime (a:=5) (f:=[(2, 1), (1649102363, 1)]) (.cons p2 (.cons p1649102363 .nil)) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p297457 : Nat.Prime 297457 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (6197, 1)]) (.cons p2 (.cons p3 (.cons p6197 .nil))) (by decide +kernel)
private theorem p1784743 : Nat.Prime 1784743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (297457, 1)]) (.cons p2 (.cons p3 (.cons p297457 .nil))) (by decide +kernel)
private theorem p824551267 : Nat.Prime 824551267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1784743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1784743 .nil))))) (by decide +kernel)
private theorem p3298205069 : Nat.Prime 3298205069 :=
  certified_prime (a:=2) (f:=[(2, 2), (824551267, 1)]) (.cons p2 (.cons p824551267 .nil)) (by decide +kernel)
private theorem row14356 : Covered 14356 14357 :=
  one (certified_pair (j:=14356) (d:=171) p3298204727 p3298205069 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p3298664321 : Nat.Prime 3298664321 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (7, 2), (293, 1), (359, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p293 (.cons p359 .nil))))) (by decide +kernel)
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p59107 : Nat.Prime 59107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p9851 .nil))) (by decide +kernel)
private theorem p236429 : Nat.Prime 236429 :=
  certified_prime (a:=2) (f:=[(2, 2), (59107, 1)]) (.cons p2 (.cons p59107 .nil)) (by decide +kernel)
private theorem p472859 : Nat.Prime 472859 :=
  certified_prime (a:=2) (f:=[(2, 1), (236429, 1)]) (.cons p2 (.cons p236429 .nil)) (by decide +kernel)
private theorem p1649332193 : Nat.Prime 1649332193 :=
  certified_prime (a:=3) (f:=[(2, 5), (109, 1), (472859, 1)]) (.cons p2 (.cons p109 (.cons p472859 .nil))) (by decide +kernel)
private theorem p3298664387 : Nat.Prime 3298664387 :=
  certified_prime (a:=2) (f:=[(2, 1), (1649332193, 1)]) (.cons p2 (.cons p1649332193 .nil)) (by decide +kernel)
private theorem row14357 : Covered 14357 14358 :=
  one (certified_pair (j:=14357) (d:=33) p3298664321 p3298664387 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p739051 : Nat.Prime 739051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p379 .nil))))) (by decide +kernel)
private theorem p274926973 : Nat.Prime 274926973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (739051, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p739051 .nil)))) (by decide +kernel)
private theorem p3299123677 : Nat.Prime 3299123677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (274926973, 1)]) (.cons p2 (.cons p3 (.cons p274926973 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3299124007 : Nat.Prime 3299124007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (17, 2), (83, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 (.cons p283 .nil))))) (by decide +kernel)
private theorem row14358 : Covered 14358 14359 :=
  one (certified_pair (j:=14358) (d:=165) p3299123677 p3299124007 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p151357 : Nat.Prime 151357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12613, 1)]) (.cons p2 (.cons p3 (.cons p12613 .nil))) (by decide +kernel)
private theorem p164979131 : Nat.Prime 164979131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1), (151357, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p151357 .nil)))) (by decide +kernel)
private theorem p3299582621 : Nat.Prime 3299582621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (164979131, 1)]) (.cons p2 (.cons p5 (.cons p164979131 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p38367257 : Nat.Prime 38367257 :=
  certified_prime (a:=3) (f:=[(2, 3), (607, 1), (7901, 1)]) (.cons p2 (.cons p607 (.cons p7901 .nil))) (by decide +kernel)
private theorem p3299584103 : Nat.Prime 3299584103 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (38367257, 1)]) (.cons p2 (.cons p43 (.cons p38367257 .nil))) (by decide +kernel)
private theorem row14359 : Covered 14359 14360 :=
  one (certified_pair (j:=14359) (d:=741) p3299582621 p3299584103 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p60427 : Nat.Prime 60427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p1087687 : Nat.Prime 1087687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (60427, 1)]) (.cons p2 (.cons p3 (.cons p60427 .nil))) (by decide +kernel)
private theorem p3300042359 : Nat.Prime 3300042359 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (41, 1), (1087687, 1)]) (.cons p2 (.cons p37 (.cons p41 (.cons p1087687 .nil)))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p1311623 : Nat.Prime 1311623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (61, 1), (827, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p827 .nil)))) (by decide +kernel)
private theorem p3300043469 : Nat.Prime 3300043469 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (37, 1), (1311623, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p1311623 .nil)))) (by decide +kernel)
private theorem row14360 : Covered 14360 14361 :=
  one (certified_pair (j:=14360) (d:=555) p3300042359 p3300043469 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p359767 : Nat.Prime 359767 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p79 .nil))))) (by decide +kernel)
private theorem p3300502459 : Nat.Prime 3300502459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (139, 1), (359767, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p359767 .nil))))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p158617 : Nat.Prime 158617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (2203, 1)]) (.cons p2 (.cons p3 (.cons p2203 .nil))) (by decide +kernel)
private theorem p3300502537 : Nat.Prime 3300502537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 2), (158617, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p158617 .nil)))) (by decide +kernel)
private theorem row14361 : Covered 14361 14362 :=
  one (certified_pair (j:=14361) (d:=39) p3300502459 p3300502537 (by decide +kernel))
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3300961889 : Nat.Prime 3300961889 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (73, 1), (6961, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p73 (.cons p6961 .nil))))) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p194839 : Nat.Prime 194839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (4639, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4639 .nil)))) (by decide +kernel)
private theorem p3300962339 : Nat.Prime 3300962339 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (197, 1), (194839, 1)]) (.cons p2 (.cons p43 (.cons p197 (.cons p194839 .nil)))) (by decide +kernel)
private theorem row14362 : Covered 14362 14363 :=
  one (certified_pair (j:=14362) (d:=225) p3300961889 p3300962339 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p235211 : Nat.Prime 235211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p547 .nil)))) (by decide +kernel)
private theorem p3301421597 : Nat.Prime 3301421597 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (29, 1), (235211, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p235211 .nil)))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3301421927 : Nat.Prime 3301421927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (41, 1), (457, 1), (8009, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p457 (.cons p8009 .nil))))) (by decide +kernel)
private theorem row14363 : Covered 14363 14364 :=
  one (certified_pair (j:=14363) (d:=165) p3301421597 p3301421927 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p396479 : Nat.Prime 396479 :=
  certified_prime (a:=13) (f:=[(2, 1), (137, 1), (1447, 1)]) (.cons p2 (.cons p137 (.cons p1447 .nil))) (by decide +kernel)
private theorem p792959 : Nat.Prime 792959 :=
  certified_prime (a:=13) (f:=[(2, 1), (396479, 1)]) (.cons p2 (.cons p396479 .nil)) (by decide +kernel)
private theorem p3301881277 : Nat.Prime 3301881277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (347, 1), (792959, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p792959 .nil)))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p91718933 : Nat.Prime 91718933 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 2), (2437, 1)]) (.cons p2 (.cons p97 (.cons p2437 .nil))) (by decide +kernel)
private theorem p183437867 : Nat.Prime 183437867 :=
  certified_prime (a:=2) (f:=[(2, 1), (91718933, 1)]) (.cons p2 (.cons p91718933 .nil)) (by decide +kernel)
private theorem p3301881607 : Nat.Prime 3301881607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (183437867, 1)]) (.cons p2 (.cons p3 (.cons p183437867 .nil))) (by decide +kernel)
private theorem row14364 : Covered 14364 14365 :=
  one (certified_pair (j:=14364) (d:=165) p3301881277 p3301881607 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p330234097 : Nat.Prime 330234097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (53, 1), (271, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p271 (.cons p479 .nil))))) (by decide +kernel)
private theorem p3302340971 : Nat.Prime 3302340971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (330234097, 1)]) (.cons p2 (.cons p5 (.cons p330234097 .nil))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p28229 : Nat.Prime 28229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7057, 1)]) (.cons p2 (.cons p7057 .nil)) (by decide +kernel)
private theorem p3302341337 : Nat.Prime 3302341337 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2089, 1), (28229, 1)]) (.cons p2 (.cons p7 (.cons p2089 (.cons p28229 .nil)))) (by decide +kernel)
private theorem row14365 : Covered 14365 14366 :=
  one (certified_pair (j:=14365) (d:=183) p3302340971 p3302341337 (by decide +kernel))
private theorem p13421 : Nat.Prime 13421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3302800733 : Nat.Prime 3302800733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (47, 1), (13421, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p47 (.cons p13421 .nil)))))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p73019 : Nat.Prime 73019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3319, 1)]) (.cons p2 (.cons p11 (.cons p3319 .nil))) (by decide +kernel)
private theorem p584153 : Nat.Prime 584153 :=
  certified_prime (a:=3) (f:=[(2, 3), (73019, 1)]) (.cons p2 (.cons p73019 .nil)) (by decide +kernel)
private theorem p3302801063 : Nat.Prime 3302801063 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (257, 1), (584153, 1)]) (.cons p2 (.cons p11 (.cons p257 (.cons p584153 .nil)))) (by decide +kernel)
private theorem row14366 : Covered 14366 14367 :=
  one (certified_pair (j:=14366) (d:=165) p3302800733 p3302801063 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p3303260461 : Nat.Prime 3303260461 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (5, 1), (23, 1), (317, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p317 (.cons p839 .nil)))))) (by decide +kernel)
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p80149 : Nat.Prime 80149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p6679 .nil))) (by decide +kernel)
private theorem p3303260887 : Nat.Prime 3303260887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6869, 1), (80149, 1)]) (.cons p2 (.cons p3 (.cons p6869 (.cons p80149 .nil)))) (by decide +kernel)
private theorem row14367 : Covered 14367 14368 :=
  one (certified_pair (j:=14367) (d:=213) p3303260461 p3303260887 (by decide +kernel))
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p13829 : Nat.Prime 13829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3457, 1)]) (.cons p2 (.cons p3457 .nil)) (by decide +kernel)
private theorem p3303720443 : Nat.Prime 3303720443 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (10859, 1), (13829, 1)]) (.cons p2 (.cons p11 (.cons p10859 (.cons p13829 .nil)))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p28909 : Nat.Prime 28909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3303720521 : Nat.Prime 3303720521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2857, 1), (28909, 1)]) (.cons p2 (.cons p5 (.cons p2857 (.cons p28909 .nil)))) (by decide +kernel)
private theorem row14368 : Covered 14368 14369 :=
  one (certified_pair (j:=14368) (d:=39) p3303720443 p3303720521 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p3304179341 : Nat.Prime 3304179341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (41, 1), (43, 1), (1217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p41 (.cons p43 (.cons p1217 .nil))))))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p97181803 : Nat.Prime 97181803 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (577, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p3119 .nil)))) (by decide +kernel)
private theorem p3304181303 : Nat.Prime 3304181303 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (97181803, 1)]) (.cons p2 (.cons p17 (.cons p97181803 .nil))) (by decide +kernel)
private theorem row14369 : Covered 14369 14370 :=
  one (certified_pair (j:=14369) (d:=981) p3304179341 p3304181303 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p3304640107 : Nat.Prime 3304640107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 7), (439, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p27538669 : Nat.Prime 27538669 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (479, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p479 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p3304640281 : Nat.Prime 3304640281 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (27538669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27538669 .nil)))) (by decide +kernel)
private theorem row14370 : Covered 14370 14371 :=
  one (certified_pair (j:=14370) (d:=87) p3304640107 p3304640281 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p32503 : Nat.Prime 32503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5417, 1)]) (.cons p2 (.cons p3 (.cons p5417 .nil))) (by decide +kernel)
private theorem p3305100059 : Nat.Prime 3305100059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (3911, 1), (32503, 1)]) (.cons p2 (.cons p13 (.cons p3911 (.cons p32503 .nil)))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p31779809 : Nat.Prime 31779809 :=
  certified_prime (a:=3) (f:=[(2, 5), (383, 1), (2593, 1)]) (.cons p2 (.cons p383 (.cons p2593 .nil))) (by decide +kernel)
private theorem p3305100137 : Nat.Prime 3305100137 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (31779809, 1)]) (.cons p2 (.cons p13 (.cons p31779809 .nil))) (by decide +kernel)
private theorem row14371 : Covered 14371 14372 :=
  one (certified_pair (j:=14371) (d:=39) p3305100059 p3305100137 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3305559629 : Nat.Prime 3305559629 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (1193, 1), (5821, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1193 (.cons p5821 .nil))))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p826390109 : Nat.Prime 826390109 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (1607, 1), (2179, 1)]) (.cons p2 (.cons p59 (.cons p1607 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p1652780219 : Nat.Prime 1652780219 :=
  certified_prime (a:=2) (f:=[(2, 1), (826390109, 1)]) (.cons p2 (.cons p826390109 .nil)) (by decide +kernel)
private theorem p3305560439 : Nat.Prime 3305560439 :=
  certified_prime (a:=11) (f:=[(2, 1), (1652780219, 1)]) (.cons p2 (.cons p1652780219 .nil)) (by decide +kernel)
private theorem row14372 : Covered 14372 14373 :=
  one (certified_pair (j:=14372) (d:=405) p3305559629 p3305560439 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p551003281 : Nat.Prime 551003281 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (479, 1), (4793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p479 (.cons p4793 .nil))))) (by decide +kernel)
private theorem p3306019687 : Nat.Prime 3306019687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (551003281, 1)]) (.cons p2 (.cons p3 (.cons p551003281 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p68875423 : Nat.Prime 68875423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (43, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 (.cons p3467 .nil)))))) (by decide +kernel)
private theorem p275501693 : Nat.Prime 275501693 :=
  certified_prime (a:=2) (f:=[(2, 2), (68875423, 1)]) (.cons p2 (.cons p68875423 .nil)) (by decide +kernel)
private theorem p3306020317 : Nat.Prime 3306020317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (275501693, 1)]) (.cons p2 (.cons p3 (.cons p275501693 .nil))) (by decide +kernel)
private theorem row14373 : Covered 14373 14374 :=
  one (certified_pair (j:=14373) (d:=315) p3306019687 p3306020317 (by decide +kernel))
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p67631 : Nat.Prime 67631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6763, 1)]) (.cons p2 (.cons p5 (.cons p6763 .nil))) (by decide +kernel)
private theorem p3306479591 : Nat.Prime 3306479591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4889, 1), (67631, 1)]) (.cons p2 (.cons p5 (.cons p4889 (.cons p67631 .nil)))) (by decide +kernel)
private theorem p85201 : Nat.Prime 85201 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p826620103 : Nat.Prime 826620103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (11, 1), (85201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p85201 .nil))))) (by decide +kernel)
private theorem p3306480413 : Nat.Prime 3306480413 :=
  certified_prime (a:=2) (f:=[(2, 2), (826620103, 1)]) (.cons p2 (.cons p826620103 .nil)) (by decide +kernel)
private theorem row14374 : Covered 14374 14375 :=
  one (certified_pair (j:=14374) (d:=411) p3306479591 p3306480413 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p3306939791 : Nat.Prime 3306939791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (17, 1), (257, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p257 (.cons p983 .nil))))))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p35945003 : Nat.Prime 35945003 :=
  certified_prime (a:=2) (f:=[(2, 1), (4027, 1), (4463, 1)]) (.cons p2 (.cons p4027 (.cons p4463 .nil))) (by decide +kernel)
private theorem p3306940277 : Nat.Prime 3306940277 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (35945003, 1)]) (.cons p2 (.cons p23 (.cons p35945003 .nil))) (by decide +kernel)
private theorem row14375 : Covered 14375 14376 :=
  one (certified_pair (j:=14375) (d:=243) p3306939791 p3306940277 (by decide +kernel))
private theorem p7874761 : Nat.Prime 7874761 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (137, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p479 .nil))))) (by decide +kernel)
private theorem p78747611 : Nat.Prime 78747611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7874761, 1)]) (.cons p2 (.cons p5 (.cons p7874761 .nil))) (by decide +kernel)
private theorem p3307399663 : Nat.Prime 3307399663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (78747611, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p78747611 .nil)))) (by decide +kernel)
private theorem p5104013 : Nat.Prime 5104013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (47, 1), (1597, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p30624079 : Nat.Prime 30624079 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5104013, 1)]) (.cons p2 (.cons p3 (.cons p5104013 .nil))) (by decide +kernel)
private theorem p3307400533 : Nat.Prime 3307400533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (30624079, 1)]) (.cons p2 (.cons p3 (.cons p30624079 .nil))) (by decide +kernel)
private theorem row14376 : Covered 14376 14377 :=
  one (certified_pair (j:=14376) (d:=435) p3307399663 p3307400533 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p3307860071 : Nat.Prime 3307860071 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (181, 1), (739, 1), (2473, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p739 (.cons p2473 .nil))))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3205291 : Nat.Prime 3205291 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p883 .nil))))) (by decide +kernel)
private theorem p826965079 : Nat.Prime 826965079 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (43, 1), (3205291, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p3205291 .nil)))) (by decide +kernel)
private theorem p3307860317 : Nat.Prime 3307860317 :=
  certified_prime (a:=2) (f:=[(2, 2), (826965079, 1)]) (.cons p2 (.cons p826965079 .nil)) (by decide +kernel)
private theorem row14377 : Covered 14377 14378 :=
  one (certified_pair (j:=14377) (d:=123) p3307860071 p3307860317 (by decide +kernel))
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3308320247 : Nat.Prime 3308320247 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (101, 1), (227, 1), (937, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p101 (.cons p227 (.cons p937 .nil)))))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p162779 : Nat.Prime 162779 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (11, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p3308320397 : Nat.Prime 3308320397 :=
  certified_prime (a:=2) (f:=[(2, 2), (5081, 1), (162779, 1)]) (.cons p2 (.cons p5081 (.cons p162779 .nil))) (by decide +kernel)
private theorem row14378 : Covered 14378 14379 :=
  one (certified_pair (j:=14378) (d:=75) p3308320247 p3308320397 (by decide +kernel))
private theorem p3308780341 : Nat.Prime 3308780341 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 5), (5, 1), (43, 1), (71, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p71 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p69779 : Nat.Prime 69779 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (251, 1)]) (.cons p2 (.cons p139 (.cons p251 .nil))) (by decide +kernel)
private theorem p3308780623 : Nat.Prime 3308780623 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (1129, 1), (69779, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1129 (.cons p69779 .nil))))) (by decide +kernel)
private theorem row14379 : Covered 14379 14380 :=
  one (certified_pair (j:=14379) (d:=141) p3308780341 p3308780623 (by decide +kernel))
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p12071 : Nat.Prime 12071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3309240509 : Nat.Prime 3309240509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (9791, 1), (12071, 1)]) (.cons p2 (.cons p7 (.cons p9791 (.cons p12071 .nil)))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1516609 : Nat.Prime 1516609 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (2633, 1)]) (.cons p2 (.cons p3 (.cons p2633 .nil))) (by decide +kernel)
private theorem p3309240839 : Nat.Prime 3309240839 :=
  certified_prime (a:=7) (f:=[(2, 1), (1091, 1), (1516609, 1)]) (.cons p2 (.cons p1091 (.cons p1516609 .nil))) (by decide +kernel)
private theorem row14380 : Covered 14380 14381 :=
  one (certified_pair (j:=14380) (d:=165) p3309240509 p3309240839 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p13933 : Nat.Prime 13933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p3309700553 : Nat.Prime 3309700553 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (1291, 1), (13933, 1)]) (.cons p2 (.cons p23 (.cons p1291 (.cons p13933 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1073881 : Nat.Prime 1073881 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p157 .nil))))) (by decide +kernel)
private theorem p3309701243 : Nat.Prime 3309701243 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1), (1073881, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p1073881 .nil)))) (by decide +kernel)
private theorem row14381 : Covered 14381 14382 :=
  one (certified_pair (j:=14381) (d:=345) p3309700553 p3309701243 (by decide +kernel))
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p206009 : Nat.Prime 206009 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (2341, 1)]) (.cons p2 (.cons p11 (.cons p2341 .nil))) (by decide +kernel)
private theorem p412019 : Nat.Prime 412019 :=
  certified_prime (a:=2) (f:=[(2, 1), (206009, 1)]) (.cons p2 (.cons p206009 .nil)) (by decide +kernel)
private theorem p3310160647 : Nat.Prime 3310160647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (103, 1), (412019, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 (.cons p412019 .nil))))) (by decide +kernel)
private theorem p117883 : Nat.Prime 117883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p471533 : Nat.Prime 471533 :=
  certified_prime (a:=2) (f:=[(2, 2), (117883, 1)]) (.cons p2 (.cons p117883 .nil)) (by decide +kernel)
private theorem p3310161661 : Nat.Prime 3310161661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (471533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p471533 .nil))))) (by decide +kernel)
private theorem row14382 : Covered 14382 14383 :=
  one (certified_pair (j:=14382) (d:=507) p3310160647 p3310161661 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p37571 : Nat.Prime 37571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p225427 : Nat.Prime 225427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37571, 1)]) (.cons p2 (.cons p3 (.cons p37571 .nil))) (by decide +kernel)
private theorem p3310620923 : Nat.Prime 3310620923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1049, 1), (225427, 1)]) (.cons p2 (.cons p7 (.cons p1049 (.cons p225427 .nil)))) (by decide +kernel)
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p82765549 : Nat.Prime 82765549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (439, 1), (5237, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p5237 .nil)))) (by decide +kernel)
private theorem p3310621961 : Nat.Prime 3310621961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (82765549, 1)]) (.cons p2 (.cons p5 (.cons p82765549 .nil))) (by decide +kernel)
private theorem row14383 : Covered 14383 14384 :=
  one (certified_pair (j:=14383) (d:=519) p3310620923 p3310621961 (by decide +kernel))
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p41388521 : Nat.Prime 41388521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (173, 1), (5981, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p3311081681 : Nat.Prime 3311081681 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (41388521, 1)]) (.cons p2 (.cons p5 (.cons p41388521 .nil))) (by decide +kernel)
private theorem p24109 : Nat.Prime 24109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p17167 : Nat.Prime 17167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p2861 .nil))) (by decide +kernel)
private theorem p68669 : Nat.Prime 68669 :=
  certified_prime (a:=2) (f:=[(2, 2), (17167, 1)]) (.cons p2 (.cons p17167 .nil)) (by decide +kernel)
private theorem p3311081843 : Nat.Prime 3311081843 :=
  certified_prime (a:=2) (f:=[(2, 1), (24109, 1), (68669, 1)]) (.cons p2 (.cons p24109 (.cons p68669 .nil))) (by decide +kernel)
private theorem row14384 : Covered 14384 14385 :=
  one (certified_pair (j:=14384) (d:=81) p3311081681 p3311081843 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p63659 : Nat.Prime 63659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4547, 1)]) (.cons p2 (.cons p7 (.cons p4547 .nil))) (by decide +kernel)
private theorem p6493219 : Nat.Prime 6493219 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (17, 1), (63659, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p63659 .nil)))) (by decide +kernel)
private theorem p3311541691 : Nat.Prime 3311541691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (6493219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p6493219 .nil))))) (by decide +kernel)
private theorem p28603 : Nat.Prime 28603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p2059417 : Nat.Prime 2059417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (28603, 1)]) (.cons p2 (.cons p3 (.cons p28603 .nil))) (by decide +kernel)
private theorem p3311542537 : Nat.Prime 3311542537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (67, 1), (2059417, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p2059417 .nil)))) (by decide +kernel)
private theorem row14385 : Covered 14385 14386 :=
  one (certified_pair (j:=14385) (d:=423) p3311541691 p3311542537 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p4813957 : Nat.Prime 4813957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (2729, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2729 .nil)))) (by decide +kernel)
private theorem p3312002417 : Nat.Prime 3312002417 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (4813957, 1)]) (.cons p2 (.cons p43 (.cons p4813957 .nil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p30181 : Nat.Prime 30181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p54869 : Nat.Prime 54869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3312002579 : Nat.Prime 3312002579 :=
  certified_prime (a:=2) (f:=[(2, 1), (30181, 1), (54869, 1)]) (.cons p2 (.cons p30181 (.cons p54869 .nil))) (by decide +kernel)
private theorem row14386 : Covered 14386 14387 :=
  one (certified_pair (j:=14386) (d:=81) p3312002417 p3312002579 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p126691 : Nat.Prime 126691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p103 .nil))))) (by decide +kernel)
private theorem p3312462887 : Nat.Prime 3312462887 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (769, 1), (126691, 1)]) (.cons p2 (.cons p17 (.cons p769 (.cons p126691 .nil)))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p3312462941 : Nat.Prime 3312462941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (1999, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1999 (.cons p2857 .nil))))) (by decide +kernel)
private theorem row14387 : Covered 14387 14388 :=
  one (certified_pair (j:=14387) (d:=27) p3312462887 p3312462941 (by decide +kernel))
private theorem p1415779 : Nat.Prime 1415779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p2593 .nil))))) (by decide +kernel)
private theorem p110430763 : Nat.Prime 110430763 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (1415779, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1415779 .nil)))) (by decide +kernel)
private theorem p3312922891 : Nat.Prime 3312922891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (110430763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p110430763 .nil)))) (by decide +kernel)
private theorem p41453 : Nat.Prime 41453 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (241, 1)]) (.cons p2 (.cons p43 (.cons p241 .nil))) (by decide +kernel)
private theorem p46012831 : Nat.Prime 46012831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (41453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41453 .nil))))) (by decide +kernel)
private theorem p3312923833 : Nat.Prime 3312923833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (46012831, 1)]) (.cons p2 (.cons p3 (.cons p46012831 .nil))) (by decide +kernel)
private theorem row14388 : Covered 14388 14389 :=
  one (certified_pair (j:=14388) (d:=471) p3312922891 p3312923833 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p63718891 : Nat.Prime 63718891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (103, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p103 (.cons p1213 .nil)))))) (by decide +kernel)
private theorem p3313382333 : Nat.Prime 3313382333 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (63718891, 1)]) (.cons p2 (.cons p13 (.cons p63718891 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3313385351 : Nat.Prime 3313385351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 2), (257, 1), (2131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p257 (.cons p2131 .nil))))) (by decide +kernel)
private theorem row14389 : Covered 14389 14390 :=
  one (certified_pair (j:=14389) (d:=1509) p3313382333 p3313385351 (by decide +kernel))
private theorem p14771 : Nat.Prime 14771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p56087 : Nat.Prime 56087 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (967, 1)]) (.cons p2 (.cons p29 (.cons p967 .nil))) (by decide +kernel)
private theorem p3313844309 : Nat.Prime 3313844309 :=
  certified_prime (a:=2) (f:=[(2, 2), (14771, 1), (56087, 1)]) (.cons p2 (.cons p14771 (.cons p56087 .nil))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p512503 : Nat.Prime 512503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (229, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p373 .nil)))) (by decide +kernel)
private theorem p3313844399 : Nat.Prime 3313844399 :=
  certified_prime (a:=13) (f:=[(2, 1), (53, 1), (61, 1), (512503, 1)]) (.cons p2 (.cons p53 (.cons p61 (.cons p512503 .nil)))) (by decide +kernel)
private theorem row14390 : Covered 14390 14391 :=
  one (certified_pair (j:=14390) (d:=45) p3313844309 p3313844399 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p46032011 : Nat.Prime 46032011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1171, 1), (3931, 1)]) (.cons p2 (.cons p5 (.cons p1171 (.cons p3931 .nil)))) (by decide +kernel)
private theorem p3314304793 : Nat.Prime 3314304793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (46032011, 1)]) (.cons p2 (.cons p3 (.cons p46032011 .nil))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p115901 : Nat.Prime 115901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p61 .nil)))) (by decide +kernel)
private theorem p552384167 : Nat.Prime 552384167 :=
  certified_prime (a:=5) (f:=[(2, 1), (2383, 1), (115901, 1)]) (.cons p2 (.cons p2383 (.cons p115901 .nil))) (by decide +kernel)
private theorem p3314305003 : Nat.Prime 3314305003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (552384167, 1)]) (.cons p2 (.cons p3 (.cons p552384167 .nil))) (by decide +kernel)
private theorem row14391 : Covered 14391 14392 :=
  one (certified_pair (j:=14391) (d:=105) p3314304793 p3314305003 (by decide +kernel))
private theorem p230833 : Nat.Prime 230833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p923333 : Nat.Prime 923333 :=
  certified_prime (a:=2) (f:=[(2, 2), (230833, 1)]) (.cons p2 (.cons p230833 .nil)) (by decide +kernel)
private theorem p3314765471 : Nat.Prime 3314765471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (359, 1), (923333, 1)]) (.cons p2 (.cons p5 (.cons p359 (.cons p923333 .nil)))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p3314765477 : Nat.Prime 3314765477 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (2617, 2)]) (.cons p2 (.cons p11 (.cons p2617 .nil))) (by decide +kernel)
private theorem row14392 : Covered 14392 14393 :=
  one (certified_pair (j:=14392) (d:=3) p3314765471 p3314765477 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p118400921 : Nat.Prime 118400921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 2), (17, 1), (1439, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p1439 .nil))))) (by decide +kernel)
private theorem p236801843 : Nat.Prime 236801843 :=
  certified_prime (a:=2) (f:=[(2, 1), (118400921, 1)]) (.cons p2 (.cons p118400921 .nil)) (by decide +kernel)
private theorem p3315225803 : Nat.Prime 3315225803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (236801843, 1)]) (.cons p2 (.cons p7 (.cons p236801843 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3315226361 : Nat.Prime 3315226361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (239, 1), (541, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p541 (.cons p641 .nil))))) (by decide +kernel)
private theorem row14393 : Covered 14393 14394 :=
  one (certified_pair (j:=14393) (d:=279) p3315225803 p3315226361 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p3315686677 : Nat.Prime 3315686677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (241, 1), (277, 1), (4139, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p277 (.cons p4139 .nil))))) (by decide +kernel)
private theorem p35449 : Nat.Prime 35449 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p3315686767 : Nat.Prime 3315686767 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (131, 1), (35449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p131 (.cons p35449 .nil)))))) (by decide +kernel)
private theorem row14394 : Covered 14394 14395 :=
  one (certified_pair (j:=14394) (d:=45) p3315686677 p3315686767 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p3316147127 : Nat.Prime 3316147127 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (37, 1), (1237, 1), (2131, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p1237 (.cons p2131 .nil))))) (by decide +kernel)
private theorem p104347 : Nat.Prime 104347 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p3316147661 : Nat.Prime 3316147661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (227, 1), (104347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p227 (.cons p104347 .nil))))) (by decide +kernel)
private theorem row14395 : Covered 14395 14396 :=
  one (certified_pair (j:=14395) (d:=267) p3316147127 p3316147661 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p1515817 : Nat.Prime 1515817 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (37, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p569 .nil)))) (by decide +kernel)
private theorem p3316607597 : Nat.Prime 3316607597 :=
  certified_prime (a:=2) (f:=[(2, 2), (547, 1), (1515817, 1)]) (.cons p2 (.cons p547 (.cons p1515817 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p3316608599 : Nat.Prime 3316608599 :=
  certified_prime (a:=13) (f:=[(2, 1), (557, 1), (1013, 1), (2939, 1)]) (.cons p2 (.cons p557 (.cons p1013 (.cons p2939 .nil)))) (by decide +kernel)
private theorem row14396 : Covered 14396 14397 :=
  one (certified_pair (j:=14396) (d:=501) p3316607597 p3316608599 (by decide +kernel))
private theorem p4725169 : Nat.Prime 4725169 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (7, 4), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3317068639 : Nat.Prime 3317068639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (4725169, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4725169 .nil)))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p3317069029 : Nat.Prime 3317069029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (1627, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1627 (.cons p1867 .nil)))))) (by decide +kernel)
private theorem row14397 : Covered 14397 14398 :=
  one (certified_pair (j:=14397) (d:=195) p3317068639 p3317069029 (by decide +kernel))
private theorem p35353 : Nat.Prime 35353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p848473 : Nat.Prime 848473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (35353, 1)]) (.cons p2 (.cons p3 (.cons p35353 .nil))) (by decide +kernel)
private theorem p3317529431 : Nat.Prime 3317529431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (848473, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p848473 .nil))))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p19379 : Nat.Prime 19379 :=
  certified_prime (a:=2) (f:=[(2, 1), (9689, 1)]) (.cons p2 (.cons p9689 .nil)) (by decide +kernel)
private theorem p829382443 : Nat.Prime 829382443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1019, 1), (19379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1019 (.cons p19379 .nil))))) (by decide +kernel)
private theorem p3317529773 : Nat.Prime 3317529773 :=
  certified_prime (a:=2) (f:=[(2, 2), (829382443, 1)]) (.cons p2 (.cons p829382443 .nil)) (by decide +kernel)
private theorem row14398 : Covered 14398 14399 :=
  one (certified_pair (j:=14398) (d:=171) p3317529431 p3317529773 (by decide +kernel))
private theorem p3606511 : Nat.Prime 3606511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (239, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p503 .nil))))) (by decide +kernel)
private theorem p36065111 : Nat.Prime 36065111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3606511, 1)]) (.cons p2 (.cons p5 (.cons p3606511 .nil))) (by decide +kernel)
private theorem p3317990213 : Nat.Prime 3317990213 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (36065111, 1)]) (.cons p2 (.cons p23 (.cons p36065111 .nil))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p130681 : Nat.Prime 130681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3317990591 : Nat.Prime 3317990591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2539, 1), (130681, 1)]) (.cons p2 (.cons p5 (.cons p2539 (.cons p130681 .nil)))) (by decide +kernel)
private theorem row14399 : Covered 14399 14400 :=
  one (certified_pair (j:=14399) (d:=189) p3317990213 p3317990591 (by decide +kernel))
private theorem p17377 : Nat.Prime 17377 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p3318450937 : Nat.Prime 3318450937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (73, 1), (109, 1), (17377, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p109 (.cons p17377 .nil))))) (by decide +kernel)
private theorem p110615051 : Nat.Prime 110615051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 2), (13, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p3318451531 : Nat.Prime 3318451531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (110615051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p110615051 .nil)))) (by decide +kernel)
private theorem row14400 : Covered 14400 14401 :=
  one (certified_pair (j:=14400) (d:=297) p3318450937 p3318451531 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1134283 : Nat.Prime 1134283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (79, 1), (2393, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p3318912059 : Nat.Prime 3318912059 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (1134283, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p1134283 .nil))))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p3318912137 : Nat.Prime 3318912137 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (2953, 1), (3797, 1)]) (.cons p2 (.cons p37 (.cons p2953 (.cons p3797 .nil)))) (by decide +kernel)
private theorem row14401 : Covered 14401 14402 :=
  one (certified_pair (j:=14401) (d:=39) p3318912059 p3318912137 (by decide +kernel))
private theorem p3319372829 : Nat.Prime 3319372829 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (53, 2), (61, 1), (167, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p61 (.cons p167 .nil))))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p28130281 : Nat.Prime 28130281 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (53, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p4423 .nil))))) (by decide +kernel)
private theorem p3319373159 : Nat.Prime 3319373159 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (28130281, 1)]) (.cons p2 (.cons p59 (.cons p28130281 .nil))) (by decide +kernel)
private theorem row14402 : Covered 14402 14403 :=
  one (certified_pair (j:=14402) (d:=165) p3319372829 p3319373159 (by decide +kernel))
private theorem p105997 : Nat.Prime 105997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p423989 : Nat.Prime 423989 :=
  certified_prime (a:=2) (f:=[(2, 2), (105997, 1)]) (.cons p2 (.cons p105997 .nil)) (by decide +kernel)
private theorem p3319833871 : Nat.Prime 3319833871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (423989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p423989 .nil))))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p17989 : Nat.Prime 17989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p1499 .nil))) (by decide +kernel)
private theorem p3319833973 : Nat.Prime 3319833973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 3), (17989, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17989 .nil))))) (by decide +kernel)
private theorem row14403 : Covered 14403 14404 :=
  one (certified_pair (j:=14403) (d:=51) p3319833871 p3319833973 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p19763659 : Nat.Prime 19763659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1), (7369, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p7369 .nil)))) (by decide +kernel)
private theorem p830073679 : Nat.Prime 830073679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (19763659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19763659 .nil)))) (by decide +kernel)
private theorem p3320294717 : Nat.Prime 3320294717 :=
  certified_prime (a:=2) (f:=[(2, 2), (830073679, 1)]) (.cons p2 (.cons p830073679 .nil)) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p358331 : Nat.Prime 358331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (5119, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5119 .nil)))) (by decide +kernel)
private theorem p3320295047 : Nat.Prime 3320295047 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (113, 1), (358331, 1)]) (.cons p2 (.cons p41 (.cons p113 (.cons p358331 .nil)))) (by decide +kernel)
private theorem row14404 : Covered 14404 14405 :=
  one (certified_pair (j:=14404) (d:=165) p3320294717 p3320295047 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p52517 : Nat.Prime 52517 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (691, 1)]) (.cons p2 (.cons p19 (.cons p691 .nil))) (by decide +kernel)
private theorem p1660377473 : Nat.Prime 1660377473 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (19, 1), (52517, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p52517 .nil)))) (by decide +kernel)
private theorem p3320754947 : Nat.Prime 3320754947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1660377473, 1)]) (.cons p2 (.cons p1660377473 .nil)) (by decide +kernel)
private theorem p22079 : Nat.Prime 22079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p44159 : Nat.Prime 44159 :=
  certified_prime (a:=11) (f:=[(2, 1), (22079, 1)]) (.cons p2 (.cons p22079 .nil)) (by decide +kernel)
private theorem p3320756801 : Nat.Prime 3320756801 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (47, 1), (44159, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p44159 .nil)))) (by decide +kernel)
private theorem row14405 : Covered 14405 14406 :=
  one (certified_pair (j:=14405) (d:=927) p3320754947 p3320756801 (by decide +kernel))
private theorem p505051 : Nat.Prime 505051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p3321215377 : Nat.Prime 3321215377 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1), (505051, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p505051 .nil)))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2550859 : Nat.Prime 2550859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (293, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p3321218419 : Nat.Prime 3321218419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (2550859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p2550859 .nil))))) (by decide +kernel)
private theorem row14406 : Covered 14406 14407 :=
  one (certified_pair (j:=14406) (d:=1521) p3321215377 p3321218419 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p95177 : Nat.Prime 95177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11897, 1)]) (.cons p2 (.cons p11897 .nil)) (by decide +kernel)
private theorem p66433547 : Nat.Prime 66433547 :=
  certified_prime (a:=2) (f:=[(2, 1), (349, 1), (95177, 1)]) (.cons p2 (.cons p349 (.cons p95177 .nil))) (by decide +kernel)
private theorem p3321677351 : Nat.Prime 3321677351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (66433547, 1)]) (.cons p2 (.cons p5 (.cons p66433547 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1501663 : Nat.Prime 1501663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (353, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p709 .nil)))) (by decide +kernel)
private theorem p3321678557 : Nat.Prime 3321678557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (1501663, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p1501663 .nil)))) (by decide +kernel)
private theorem row14407 : Covered 14407 14408 :=
  one (certified_pair (j:=14407) (d:=603) p3321677351 p3321678557 (by decide +kernel))
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p165941 : Nat.Prime 165941 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (8297, 1)]) (.cons p2 (.cons p5 (.cons p8297 .nil))) (by decide +kernel)
private theorem p18253511 : Nat.Prime 18253511 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (11, 1), (165941, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p165941 .nil)))) (by decide +kernel)
private theorem p3322139003 : Nat.Prime 3322139003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (18253511, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p18253511 .nil)))) (by decide +kernel)
private theorem p220301 : Nat.Prime 220301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (2203, 1)]) (.cons p2 (.cons p5 (.cons p2203 .nil))) (by decide +kernel)
private theorem p3322139081 : Nat.Prime 3322139081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (29, 1), (220301, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p220301 .nil))))) (by decide +kernel)
private theorem row14408 : Covered 14408 14409 :=
  one (certified_pair (j:=14408) (d:=39) p3322139003 p3322139081 (by decide +kernel))
private theorem p27688333 : Nat.Prime 27688333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 4), (31, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3322599961 : Nat.Prime 3322599961 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (27688333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27688333 .nil)))) (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p406583 : Nat.Prime 406583 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (18481, 1)]) (.cons p2 (.cons p11 (.cons p18481 .nil))) (by decide +kernel)
private theorem p813167 : Nat.Prime 813167 :=
  certified_prime (a:=5) (f:=[(2, 1), (406583, 1)]) (.cons p2 (.cons p406583 .nil)) (by decide +kernel)
private theorem p3322600363 : Nat.Prime 3322600363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (227, 1), (813167, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p813167 .nil)))) (by decide +kernel)
private theorem row14409 : Covered 14409 14410 :=
  one (certified_pair (j:=14409) (d:=201) p3322599961 p3322600363 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p93581 : Nat.Prime 93581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (4679, 1)]) (.cons p2 (.cons p5 (.cons p4679 .nil))) (by decide +kernel)
private theorem p3323061311 : Nat.Prime 3323061311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (67, 1), (93581, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p67 (.cons p93581 .nil))))) (by decide +kernel)
private theorem p3323061317 : Nat.Prime 3323061317 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (37, 2), (41, 2)]) (.cons p2 (.cons p19 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem row14410 : Covered 14410 14411 :=
  one (certified_pair (j:=14410) (d:=3) p3323061311 p3323061317 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p9550351 : Nat.Prime 9550351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p57302107 : Nat.Prime 57302107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9550351, 1)]) (.cons p2 (.cons p3 (.cons p9550351 .nil))) (by decide +kernel)
private theorem p3323522207 : Nat.Prime 3323522207 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (57302107, 1)]) (.cons p2 (.cons p29 (.cons p57302107 .nil))) (by decide +kernel)
private theorem p72763 : Nat.Prime 72763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p181 .nil)))) (by decide +kernel)
private theorem p3323522789 : Nat.Prime 3323522789 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (601, 1), (72763, 1)]) (.cons p2 (.cons p19 (.cons p601 (.cons p72763 .nil)))) (by decide +kernel)
private theorem row14411 : Covered 14411 14412 :=
  one (certified_pair (j:=14411) (d:=291) p3323522207 p3323522789 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p184665757 : Nat.Prime 184665757 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (11, 1), (421, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p421 (.cons p3323 .nil))))) (by decide +kernel)
private theorem p3323983627 : Nat.Prime 3323983627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (184665757, 1)]) (.cons p2 (.cons p3 (.cons p184665757 .nil))) (by decide +kernel)
private theorem p149729 : Nat.Prime 149729 :=
  certified_prime (a:=3) (f:=[(2, 5), (4679, 1)]) (.cons p2 (.cons p4679 .nil)) (by decide +kernel)
private theorem p3323983801 : Nat.Prime 3323983801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (37, 1), (149729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p149729 .nil))))) (by decide +kernel)
private theorem row14412 : Covered 14412 14413 :=
  one (certified_pair (j:=14412) (d:=87) p3323983627 p3323983801 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p3324444887 : Nat.Prime 3324444887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (23, 1), (911, 1), (1619, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p911 (.cons p1619 .nil))))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p75555569 : Nat.Prime 75555569 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (151, 1), (2843, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p2843 .nil)))) (by decide +kernel)
private theorem p3324445037 : Nat.Prime 3324445037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (75555569, 1)]) (.cons p2 (.cons p11 (.cons p75555569 .nil))) (by decide +kernel)
private theorem row14413 : Covered 14413 14414 :=
  one (certified_pair (j:=14413) (d:=75) p3324444887 p3324445037 (by decide +kernel))
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p119429 : Nat.Prime 119429 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (409, 1)]) (.cons p2 (.cons p73 (.cons p409 .nil))) (by decide +kernel)
private theorem p1433149 : Nat.Prime 1433149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (119429, 1)]) (.cons p2 (.cons p3 (.cons p119429 .nil))) (by decide +kernel)
private theorem p3324905681 : Nat.Prime 3324905681 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (29, 1), (1433149, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1433149 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3324906803 : Nat.Prime 3324906803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (43, 1), (113, 1), (1321, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 (.cons p113 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem row14414 : Covered 14414 14415 :=
  one (certified_pair (j:=14414) (d:=561) p3324905681 p3324906803 (by decide +kernel))
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p37199 : Nat.Prime 37199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2657, 1)]) (.cons p2 (.cons p7 (.cons p2657 .nil))) (by decide +kernel)
private theorem p3325367407 : Nat.Prime 3325367407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (317, 1), (37199, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p317 (.cons p37199 .nil))))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p3325367701 : Nat.Prime 3325367701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (829, 1), (4457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p829 (.cons p4457 .nil))))) (by decide +kernel)
private theorem row14415 : Covered 14415 14416 :=
  one (certified_pair (j:=14415) (d:=147) p3325367407 p3325367701 (by decide +kernel))
private theorem p118779601 : Nat.Prime 118779601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (31, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p103 .nil))))) (by decide +kernel)
private theorem p3325828829 : Nat.Prime 3325828829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (118779601, 1)]) (.cons p2 (.cons p7 (.cons p118779601 .nil))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p23981 : Nat.Prime 23981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3325828967 : Nat.Prime 3325828967 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (4079, 1), (23981, 1)]) (.cons p2 (.cons p17 (.cons p4079 (.cons p23981 .nil)))) (by decide +kernel)
private theorem row14416 : Covered 14416 14417 :=
  one (certified_pair (j:=14416) (d:=69) p3325828829 p3325828967 (by decide +kernel))
private theorem p9343511 : Nat.Prime 9343511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (29, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p101 .nil))))) (by decide +kernel)
private theorem p3326289917 : Nat.Prime 3326289917 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (9343511, 1)]) (.cons p2 (.cons p89 (.cons p9343511 .nil))) (by decide +kernel)
private theorem p170579 : Nat.Prime 170579 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (29, 1), (173, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p173 .nil)))) (by decide +kernel)
private theorem p25586851 : Nat.Prime 25586851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (170579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p170579 .nil)))) (by decide +kernel)
private theorem p3326290631 : Nat.Prime 3326290631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (25586851, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p25586851 .nil)))) (by decide +kernel)
private theorem row14417 : Covered 14417 14418 :=
  one (certified_pair (j:=14417) (d:=357) p3326289917 p3326290631 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p3326751367 : Nat.Prime 3326751367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (709, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p709 (.cons p5179 .nil))))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p69307333 : Nat.Prime 69307333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (79, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p79 (.cons p2521 .nil))))) (by decide +kernel)
private theorem p277229333 : Nat.Prime 277229333 :=
  certified_prime (a:=2) (f:=[(2, 2), (69307333, 1)]) (.cons p2 (.cons p69307333 .nil)) (by decide +kernel)
private theorem p3326751997 : Nat.Prime 3326751997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (277229333, 1)]) (.cons p2 (.cons p3 (.cons p277229333 .nil))) (by decide +kernel)
private theorem row14418 : Covered 14418 14419 :=
  one (certified_pair (j:=14418) (d:=315) p3326751367 p3326751997 (by decide +kernel))
private theorem p36473 : Nat.Prime 36473 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (97, 1)]) (.cons p2 (.cons p47 (.cons p97 .nil))) (by decide +kernel)
private theorem p831803239 : Nat.Prime 831803239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (181, 1), (36473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p36473 .nil))))) (by decide +kernel)
private theorem p3327212957 : Nat.Prime 3327212957 :=
  certified_prime (a:=2) (f:=[(2, 2), (831803239, 1)]) (.cons p2 (.cons p831803239 .nil)) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p13859 : Nat.Prime 13859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p13 (.cons p41 .nil))) (by decide +kernel)
private theorem p1663606643 : Nat.Prime 1663606643 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1277, 1), (13859, 1)]) (.cons p2 (.cons p47 (.cons p1277 (.cons p13859 .nil)))) (by decide +kernel)
private theorem p3327213287 : Nat.Prime 3327213287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1663606643, 1)]) (.cons p2 (.cons p1663606643 .nil)) (by decide +kernel)
private theorem row14419 : Covered 14419 14420 :=
  one (certified_pair (j:=14419) (d:=165) p3327212957 p3327213287 (by decide +kernel))
private theorem p2898671 : Nat.Prime 2898671 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (17, 3), (59, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3327674309 : Nat.Prime 3327674309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (2898671, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p2898671 .nil)))) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p412147 : Nat.Prime 412147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (3271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3271 .nil)))) (by decide +kernel)
private theorem p3327674879 : Nat.Prime 3327674879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (367, 1), (412147, 1)]) (.cons p2 (.cons p11 (.cons p367 (.cons p412147 .nil)))) (by decide +kernel)
private theorem row14420 : Covered 14420 14421 :=
  one (certified_pair (j:=14420) (d:=285) p3327674309 p3327674879 (by decide +kernel))
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p869419 : Nat.Prime 869419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (4391, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4391 .nil)))) (by decide +kernel)
private theorem p3328135933 : Nat.Prime 3328135933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (869419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p869419 .nil))))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p622547 : Nat.Prime 622547 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (3209, 1)]) (.cons p2 (.cons p97 (.cons p3209 .nil))) (by decide +kernel)
private theorem p3328136263 : Nat.Prime 3328136263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (11, 1), (622547, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p622547 .nil)))) (by decide +kernel)
private theorem row14421 : Covered 14421 14422 :=
  one (certified_pair (j:=14421) (d:=165) p3328135933 p3328136263 (by decide +kernel))
private theorem p118878481 : Nat.Prime 118878481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (103, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p3328597469 : Nat.Prime 3328597469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (118878481, 1)]) (.cons p2 (.cons p7 (.cons p118878481 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p641843 : Nat.Prime 641843 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (5261, 1)]) (.cons p2 (.cons p61 (.cons p5261 .nil))) (by decide +kernel)
private theorem p3328597799 : Nat.Prime 3328597799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2593, 1), (641843, 1)]) (.cons p2 (.cons p2593 (.cons p641843 .nil))) (by decide +kernel)
private theorem row14422 : Covered 14422 14423 :=
  one (certified_pair (j:=14422) (d:=165) p3328597469 p3328597799 (by decide +kernel))
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p118894969 : Nat.Prime 118894969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (229, 1), (7211, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p7211 .nil)))) (by decide +kernel)
private theorem p3329059133 : Nat.Prime 3329059133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (118894969, 1)]) (.cons p2 (.cons p7 (.cons p118894969 .nil))) (by decide +kernel)
private theorem p411503 : Nat.Prime 411503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3329059271 : Nat.Prime 3329059271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (809, 1), (411503, 1)]) (.cons p2 (.cons p5 (.cons p809 (.cons p411503 .nil)))) (by decide +kernel)
private theorem row14423 : Covered 14423 14424 :=
  one (certified_pair (j:=14423) (d:=69) p3329059133 p3329059271 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p13901 : Nat.Prime 13901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (139, 1)]) (.cons p2 (.cons p5 (.cons p139 .nil))) (by decide +kernel)
private theorem p27803 : Nat.Prime 27803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13901, 1)]) (.cons p2 (.cons p13901 .nil)) (by decide +kernel)
private theorem p3329520463 : Nat.Prime 3329520463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (6653, 1), (27803, 1)]) (.cons p2 (.cons p3 (.cons p6653 (.cons p27803 .nil)))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p47147 : Nat.Prime 47147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2143, 1)]) (.cons p2 (.cons p11 (.cons p2143 .nil))) (by decide +kernel)
private theorem p3329521141 : Nat.Prime 3329521141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (107, 1), (47147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 (.cons p47147 .nil)))))) (by decide +kernel)
private theorem row14424 : Covered 14424 14425 :=
  one (certified_pair (j:=14424) (d:=339) p3329520463 p3329521141 (by decide +kernel))
private theorem p14821 : Nat.Prime 14821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3329982281 : Nat.Prime 3329982281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (137, 1), (14821, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p137 (.cons p14821 .nil))))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p759923 : Nat.Prime 759923 :=
  certified_prime (a:=2) (f:=[(2, 1), (409, 1), (929, 1)]) (.cons p2 (.cons p409 (.cons p929 .nil))) (by decide +kernel)
private theorem p3329982587 : Nat.Prime 3329982587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (313, 1), (759923, 1)]) (.cons p2 (.cons p7 (.cons p313 (.cons p759923 .nil)))) (by decide +kernel)
private theorem row14425 : Covered 14425 14426 :=
  one (certified_pair (j:=14425) (d:=153) p3329982281 p3329982587 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3330443213 : Nat.Prime 3330443213 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (179, 1), (227, 1), (661, 1)]) (.cons p2 (.cons p31 (.cons p179 (.cons p227 (.cons p661 .nil))))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3330444983 : Nat.Prime 3330444983 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (73, 1), (641, 1), (1873, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p641 (.cons p1873 .nil))))) (by decide +kernel)
private theorem row14426 : Covered 14426 14427 :=
  one (certified_pair (j:=14426) (d:=885) p3330443213 p3330444983 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p61683439 : Nat.Prime 61683439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (163, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p163 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p3330905707 : Nat.Prime 3330905707 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 3), (61683439, 1)]) (.cons p2 (.cons p3 (.cons p61683439 .nil))) (by decide +kernel)
private theorem p1632797 : Nat.Prime 1632797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (863, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p863 .nil)))) (by decide +kernel)
private theorem p3330905881 : Nat.Prime 3330905881 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (1632797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1632797 .nil))))) (by decide +kernel)
private theorem row14427 : Covered 14427 14428 :=
  one (certified_pair (j:=14427) (d:=87) p3330905707 p3330905881 (by decide +kernel))
private theorem p128873 : Nat.Prime 128873 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (181, 1)]) (.cons p2 (.cons p89 (.cons p181 .nil))) (by decide +kernel)
private theorem p3331367051 : Nat.Prime 3331367051 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (47, 1), (128873, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p128873 .nil))))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p1070491 : Nat.Prime 1070491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2099 .nil))))) (by decide +kernel)
private theorem p3331367993 : Nat.Prime 3331367993 :=
  certified_prime (a:=3) (f:=[(2, 3), (389, 1), (1070491, 1)]) (.cons p2 (.cons p389 (.cons p1070491 .nil))) (by decide +kernel)
private theorem row14428 : Covered 14428 14429 :=
  one (certified_pair (j:=14428) (d:=471) p3331367051 p3331367993 (by decide +kernel))
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p25633 : Nat.Prime 25633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p3331828607 : Nat.Prime 3331828607 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (3823, 1), (25633, 1)]) (.cons p2 (.cons p17 (.cons p3823 (.cons p25633 .nil)))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p397973 : Nat.Prime 397973 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (2689, 1)]) (.cons p2 (.cons p37 (.cons p2689 .nil))) (by decide +kernel)
private theorem p3331829957 : Nat.Prime 3331829957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (23, 1), (397973, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p397973 .nil))))) (by decide +kernel)
private theorem row14429 : Covered 14429 14430 :=
  one (certified_pair (j:=14429) (d:=675) p3331828607 p3331829957 (by decide +kernel))
private theorem p8677841 : Nat.Prime 8677841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (67, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p277690913 : Nat.Prime 277690913 :=
  certified_prime (a:=3) (f:=[(2, 5), (8677841, 1)]) (.cons p2 (.cons p8677841 .nil)) (by decide +kernel)
private theorem p3332290957 : Nat.Prime 3332290957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (277690913, 1)]) (.cons p2 (.cons p3 (.cons p277690913 .nil))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p53453 : Nat.Prime 53453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p106907 : Nat.Prime 106907 :=
  certified_prime (a:=2) (f:=[(2, 1), (53453, 1)]) (.cons p2 (.cons p53453 .nil)) (by decide +kernel)
private theorem p3332291191 : Nat.Prime 3332291191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1039, 1), (106907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1039 (.cons p106907 .nil))))) (by decide +kernel)
private theorem row14430 : Covered 14430 14431 :=
  one (certified_pair (j:=14430) (d:=117) p3332290957 p3332291191 (by decide +kernel))
private theorem p252443 : Nat.Prime 252443 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (1117, 1)]) (.cons p2 (.cons p113 (.cons p1117 .nil))) (by decide +kernel)
private theorem p3332752487 : Nat.Prime 3332752487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (41, 1), (252443, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p41 (.cons p252443 .nil))))) (by decide +kernel)
private theorem p512101 : Nat.Prime 512101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 .nil)))) (by decide +kernel)
private theorem p3332753309 : Nat.Prime 3332753309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1627, 1), (512101, 1)]) (.cons p2 (.cons p1627 (.cons p512101 .nil))) (by decide +kernel)
private theorem row14431 : Covered 14431 14432 :=
  one (certified_pair (j:=14431) (d:=411) p3332752487 p3332753309 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p57493 : Nat.Prime 57493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1597, 1)]) (.cons p2 (.cons p3 (.cons p1597 .nil))) (by decide +kernel)
private theorem p3333214169 : Nat.Prime 3333214169 :=
  certified_prime (a:=3) (f:=[(2, 3), (7247, 1), (57493, 1)]) (.cons p2 (.cons p7247 (.cons p57493 .nil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p1097897 : Nat.Prime 1097897 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p233 .nil)))) (by decide +kernel)
private theorem p72461203 : Nat.Prime 72461203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1097897, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1097897 .nil)))) (by decide +kernel)
private theorem p3333215339 : Nat.Prime 3333215339 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (72461203, 1)]) (.cons p2 (.cons p23 (.cons p72461203 .nil))) (by decide +kernel)
private theorem row14432 : Covered 14432 14433 :=
  one (certified_pair (j:=14432) (d:=585) p3333214169 p3333215339 (by decide +kernel))
private theorem p514933 : Nat.Prime 514933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (47, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3333676243 : Nat.Prime 3333676243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (83, 1), (514933, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p514933 .nil))))) (by decide +kernel)
private theorem p67103 : Nat.Prime 67103 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4793, 1)]) (.cons p2 (.cons p7 (.cons p4793 .nil))) (by decide +kernel)
private theorem p3333677041 : Nat.Prime 3333677041 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 3), (5, 1), (23, 1), (67103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p67103 .nil))))) (by decide +kernel)
private theorem row14433 : Covered 14433 14434 :=
  one (certified_pair (j:=14433) (d:=399) p3333676243 p3333677041 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p30310349 : Nat.Prime 30310349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1373, 1), (5519, 1)]) (.cons p2 (.cons p1373 (.cons p5519 .nil))) (by decide +kernel)
private theorem p3334138391 : Nat.Prime 3334138391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (30310349, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p30310349 .nil)))) (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p3334138733 : Nat.Prime 3334138733 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (2111, 1), (6473, 1)]) (.cons p2 (.cons p61 (.cons p2111 (.cons p6473 .nil)))) (by decide +kernel)
private theorem row14434 : Covered 14434 14435 :=
  one (certified_pair (j:=14434) (d:=171) p3334138391 p3334138733 (by decide +kernel))
private theorem p3334600457 : Nat.Prime 3334600457 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (1439, 1), (1549, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p1439 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p31907 : Nat.Prime 31907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3334600571 : Nat.Prime 3334600571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1493, 1), (31907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1493 (.cons p31907 .nil))))) (by decide +kernel)
private theorem row14435 : Covered 14435 14436 :=
  one (certified_pair (j:=14435) (d:=57) p3334600457 p3334600571 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p77773 : Nat.Prime 77773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6481, 1)]) (.cons p2 (.cons p3 (.cons p6481 .nil))) (by decide +kernel)
private theorem p3335061787 : Nat.Prime 3335061787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1021, 1), (77773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1021 (.cons p77773 .nil))))) (by decide +kernel)
private theorem p27109 : Nat.Prime 27109 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p596399 : Nat.Prime 596399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (27109, 1)]) (.cons p2 (.cons p11 (.cons p27109 .nil))) (by decide +kernel)
private theorem p3335063209 : Nat.Prime 3335063209 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (233, 1), (596399, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p596399 .nil)))) (by decide +kernel)
private theorem row14436 : Covered 14436 14437 :=
  one (certified_pair (j:=14436) (d:=711) p3335061787 p3335063209 (by decide +kernel))
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p21247 : Nat.Prime 21247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p3541 .nil))) (by decide +kernel)
private theorem p3335524037 : Nat.Prime 3335524037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (3019, 1), (21247, 1)]) (.cons p2 (.cons p13 (.cons p3019 (.cons p21247 .nil)))) (by decide +kernel)
private theorem p47650357 : Nat.Prime 47650357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 7), (13, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p419 .nil)))) (by decide +kernel)
private theorem p3335524991 : Nat.Prime 3335524991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (47650357, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47650357 .nil)))) (by decide +kernel)
private theorem row14437 : Covered 14437 14438 :=
  one (certified_pair (j:=14437) (d:=477) p3335524037 p3335524991 (by decide +kernel))
private theorem p131701 : Nat.Prime 131701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 .nil)))) (by decide +kernel)
private theorem p3335986331 : Nat.Prime 3335986331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (149, 1), (131701, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p149 (.cons p131701 .nil))))) (by decide +kernel)
private theorem p503621 : Nat.Prime 503621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p149 .nil)))) (by decide +kernel)
private theorem p3021727 : Nat.Prime 3021727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (503621, 1)]) (.cons p2 (.cons p3 (.cons p503621 .nil))) (by decide +kernel)
private theorem p18130363 : Nat.Prime 18130363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3021727, 1)]) (.cons p2 (.cons p3 (.cons p3021727 .nil))) (by decide +kernel)
private theorem p3335986793 : Nat.Prime 3335986793 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (18130363, 1)]) (.cons p2 (.cons p23 (.cons p18130363 .nil))) (by decide +kernel)
private theorem row14438 : Covered 14438 14439 :=
  one (certified_pair (j:=14438) (d:=231) p3335986331 p3335986793 (by decide +kernel))
private theorem p631903 : Nat.Prime 631903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p241 .nil))))) (by decide +kernel)
private theorem p3336447841 : Nat.Prime 3336447841 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (11, 1), (631903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p631903 .nil))))) (by decide +kernel)
private theorem p3336449443 : Nat.Prime 3336449443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (97, 1), (283, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p97 (.cons p283 (.cons p431 .nil)))))) (by decide +kernel)
private theorem row14439 : Covered 14439 14440 :=
  one (certified_pair (j:=14439) (d:=801) p3336447841 p3336449443 (by decide +kernel))
private theorem p63331 : Nat.Prime 63331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p3336910391 : Nat.Prime 3336910391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (479, 1), (63331, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p479 (.cons p63331 .nil))))) (by decide +kernel)
private theorem p11489 : Nat.Prime 11489 :=
  certified_prime (a:=3) (f:=[(2, 5), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p3336911117 : Nat.Prime 3336911117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (23, 1), (41, 1), (11489, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p41 (.cons p11489 .nil)))))) (by decide +kernel)
private theorem row14440 : Covered 14440 14441 :=
  one (certified_pair (j:=14440) (d:=363) p3336910391 p3336911117 (by decide +kernel))
private theorem p3337372517 : Nat.Prime 3337372517 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (509, 1), (5237, 1)]) (.cons p2 (.cons p313 (.cons p509 (.cons p5237 .nil)))) (by decide +kernel)
private theorem p87517 : Nat.Prime 87517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p3337373279 : Nat.Prime 3337373279 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (829, 1), (87517, 1)]) (.cons p2 (.cons p23 (.cons p829 (.cons p87517 .nil)))) (by decide +kernel)
private theorem row14441 : Covered 14441 14442 :=
  one (certified_pair (j:=14441) (d:=381) p3337372517 p3337373279 (by decide +kernel))
private theorem p9719 : Nat.Prime 9719 :=
  certified_prime (a:=17) (f:=[(2, 1), (43, 1), (113, 1)]) (.cons p2 (.cons p43 (.cons p113 .nil))) (by decide +kernel)
private theorem p3337835047 : Nat.Prime 3337835047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (37, 1), (9719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p37 (.cons p9719 .nil))))))) (by decide +kernel)
private theorem p179453 : Nat.Prime 179453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p358907 : Nat.Prime 358907 :=
  certified_prime (a:=2) (f:=[(2, 1), (179453, 1)]) (.cons p2 (.cons p179453 .nil)) (by decide +kernel)
private theorem p3337835101 : Nat.Prime 3337835101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (31, 1), (358907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p358907 .nil))))) (by decide +kernel)
private theorem row14442 : Covered 14442 14443 :=
  one (certified_pair (j:=14442) (d:=27) p3337835047 p3337835101 (by decide +kernel))
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p17093 : Nat.Prime 17093 :=
  certified_prime (a:=2) (f:=[(2, 2), (4273, 1)]) (.cons p2 (.cons p4273 .nil)) (by decide +kernel)
private theorem p97651 : Nat.Prime 97651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p3338297087 : Nat.Prime 3338297087 :=
  certified_prime (a:=5) (f:=[(2, 1), (17093, 1), (97651, 1)]) (.cons p2 (.cons p17093 (.cons p97651 .nil))) (by decide +kernel)
private theorem p747157 : Nat.Prime 747157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p113 .nil))))) (by decide +kernel)
private theorem p3338297477 : Nat.Prime 3338297477 :=
  certified_prime (a:=2) (f:=[(2, 2), (1117, 1), (747157, 1)]) (.cons p2 (.cons p1117 (.cons p747157 .nil))) (by decide +kernel)
private theorem row14443 : Covered 14443 14444 :=
  one (certified_pair (j:=14443) (d:=195) p3338297087 p3338297477 (by decide +kernel))
private theorem p36209 : Nat.Prime 36209 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (73, 1)]) (.cons p2 (.cons p31 (.cons p73 .nil))) (by decide +kernel)
private theorem p98198809 : Nat.Prime 98198809 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (113, 1), (36209, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p36209 .nil)))) (by decide +kernel)
private theorem p3338759507 : Nat.Prime 3338759507 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (98198809, 1)]) (.cons p2 (.cons p17 (.cons p98198809 .nil))) (by decide +kernel)
private theorem p408361 : Nat.Prime 408361 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3338759537 : Nat.Prime 3338759537 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (73, 1), (408361, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p408361 .nil)))) (by decide +kernel)
private theorem row14444 : Covered 14444 14445 :=
  one (certified_pair (j:=14444) (d:=15) p3338759507 p3338759537 (by decide +kernel))
private theorem p92849 : Nat.Prime 92849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (829, 1)]) (.cons p2 (.cons p7 (.cons p829 .nil))) (by decide +kernel)
private theorem p15041539 : Nat.Prime 15041539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (92849, 1)]) (.cons p2 (.cons p3 (.cons p92849 .nil))) (by decide +kernel)
private theorem p3339221659 : Nat.Prime 3339221659 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (37, 1), (15041539, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p15041539 .nil)))) (by decide +kernel)
private theorem p3339221929 : Nat.Prime 3339221929 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (79, 1), (311, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p311 (.cons p809 .nil)))))) (by decide +kernel)
private theorem row14445 : Covered 14445 14446 :=
  one (certified_pair (j:=14445) (d:=135) p3339221659 p3339221929 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p3339683957 : Nat.Prime 3339683957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4127, 1), (28901, 1)]) (.cons p2 (.cons p7 (.cons p4127 (.cons p28901 .nil)))) (by decide +kernel)
private theorem p100333 : Nat.Prime 100333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p3339684239 : Nat.Prime 3339684239 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (89, 1), (100333, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p89 (.cons p100333 .nil))))) (by decide +kernel)
private theorem row14446 : Covered 14446 14447 :=
  one (certified_pair (j:=14446) (d:=141) p3339683957 p3339684239 (by decide +kernel))
private theorem p2316329 : Nat.Prime 2316329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (19, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p311 .nil)))) (by decide +kernel)
private theorem p3340146419 : Nat.Prime 3340146419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (103, 1), (2316329, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p2316329 .nil)))) (by decide +kernel)
private theorem p3340146449 : Nat.Prime 3340146449 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1), (601, 1), (2131, 1)]) (.cons p2 (.cons p163 (.cons p601 (.cons p2131 .nil)))) (by decide +kernel)
private theorem row14447 : Covered 14447 14448 :=
  one (certified_pair (j:=14447) (d:=15) p3340146419 p3340146449 (by decide +kernel))
private theorem p1632751 : Nat.Prime 1632751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p311 .nil))))) (by decide +kernel)
private theorem p3340608547 : Nat.Prime 3340608547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (1632751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p1632751 .nil))))) (by decide +kernel)
private theorem p3340609057 : Nat.Prime 3340609057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (23, 1), (113, 1), (4463, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 (.cons p4463 .nil))))) (by decide +kernel)
private theorem row14448 : Covered 14448 14449 :=
  one (certified_pair (j:=14448) (d:=255) p3340608547 p3340609057 (by decide +kernel))
private theorem p21319 : Nat.Prime 21319 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3341071043 : Nat.Prime 3341071043 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (617, 1), (21319, 1)]) (.cons p2 (.cons p127 (.cons p617 (.cons p21319 .nil)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p3341071361 : Nat.Prime 3341071361 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 1), (11, 2), (5393, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5393 .nil)))) (by decide +kernel)
private theorem row14449 : Covered 14449 14450 :=
  one (certified_pair (j:=14449) (d:=159) p3341071043 p3341071361 (by decide +kernel))
private theorem p328891 : Nat.Prime 328891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p577 .nil))))) (by decide +kernel)
private theorem p3288911 : Nat.Prime 3288911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (328891, 1)]) (.cons p2 (.cons p5 (.cons p328891 .nil))) (by decide +kernel)
private theorem p3341533577 : Nat.Prime 3341533577 :=
  certified_prime (a:=3) (f:=[(2, 3), (127, 1), (3288911, 1)]) (.cons p2 (.cons p127 (.cons p3288911 .nil))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p197257 : Nat.Prime 197257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (8219, 1)]) (.cons p2 (.cons p3 (.cons p8219 .nil))) (by decide +kernel)
private theorem p30377579 : Nat.Prime 30377579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (197257, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p197257 .nil)))) (by decide +kernel)
private theorem p3341533691 : Nat.Prime 3341533691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (30377579, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p30377579 .nil)))) (by decide +kernel)
private theorem row14450 : Covered 14450 14451 :=
  one (certified_pair (j:=14450) (d:=57) p3341533577 p3341533691 (by decide +kernel))
private theorem p1403021 : Nat.Prime 1403021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p41 (.cons p59 .nil))))) (by decide +kernel)
private theorem p3341996023 : Nat.Prime 3341996023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (397, 1), (1403021, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p1403021 .nil)))) (by decide +kernel)
private theorem p63281 : Nat.Prime 63281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p3341996173 : Nat.Prime 3341996173 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (163, 1), (63281, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p63281 .nil)))) (by decide +kernel)
private theorem row14451 : Covered 14451 14452 :=
  one (certified_pair (j:=14451) (d:=75) p3341996023 p3341996173 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p149417 : Nat.Prime 149417 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (983, 1)]) (.cons p2 (.cons p19 (.cons p983 .nil))) (by decide +kernel)
private theorem p3342458291 : Nat.Prime 3342458291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2237, 1), (149417, 1)]) (.cons p2 (.cons p5 (.cons p2237 (.cons p149417 .nil)))) (by decide +kernel)
private theorem p4973897 : Nat.Prime 4973897 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (43, 1), (761, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p761 .nil)))) (by decide +kernel)
private theorem p29843383 : Nat.Prime 29843383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4973897, 1)]) (.cons p2 (.cons p3 (.cons p4973897 .nil))) (by decide +kernel)
private theorem p3342458897 : Nat.Prime 3342458897 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (29843383, 1)]) (.cons p2 (.cons p7 (.cons p29843383 .nil))) (by decide +kernel)
private theorem row14452 : Covered 14452 14453 :=
  one (certified_pair (j:=14452) (d:=303) p3342458291 p3342458897 (by decide +kernel))
private theorem p175463 : Nat.Prime 175463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p151 .nil)))) (by decide +kernel)
private theorem p3342921077 : Nat.Prime 3342921077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (433, 1), (175463, 1)]) (.cons p2 (.cons p11 (.cons p433 (.cons p175463 .nil)))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p16871 : Nat.Prime 16871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p3342921167 : Nat.Prime 3342921167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (7621, 1), (16871, 1)]) (.cons p2 (.cons p13 (.cons p7621 (.cons p16871 .nil)))) (by decide +kernel)
private theorem row14453 : Covered 14453 14454 :=
  one (certified_pair (j:=14453) (d:=45) p3342921077 p3342921167 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3343382041 : Nat.Prime 3343382041 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (53, 1), (521, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p521 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p62351 : Nat.Prime 62351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3343385323 : Nat.Prime 3343385323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (331, 1), (62351, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p62351 .nil)))) (by decide +kernel)
private theorem row14454 : Covered 14454 14455 :=
  one (certified_pair (j:=14454) (d:=1641) p3343382041 p3343385323 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p3343846169 : Nat.Prime 3343846169 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (23, 1), (191, 1), (563, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p191 (.cons p563 .nil))))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p74311 : Nat.Prime 74311 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (2477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p3343846379 : Nat.Prime 3343846379 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (151, 1), (74311, 1)]) (.cons p2 (.cons p149 (.cons p151 (.cons p74311 .nil)))) (by decide +kernel)
private theorem row14455 : Covered 14455 14456 :=
  one (certified_pair (j:=14455) (d:=105) p3343846169 p3343846379 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p12143 : Nat.Prime 12143 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (467, 1)]) (.cons p2 (.cons p13 (.cons p467 .nil))) (by decide +kernel)
private theorem p170003 : Nat.Prime 170003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (12143, 1)]) (.cons p2 (.cons p7 (.cons p12143 .nil))) (by decide +kernel)
private theorem p340007 : Nat.Prime 340007 :=
  certified_prime (a:=5) (f:=[(2, 1), (170003, 1)]) (.cons p2 (.cons p170003 .nil)) (by decide +kernel)
private theorem p3344308853 : Nat.Prime 3344308853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2459, 1), (340007, 1)]) (.cons p2 (.cons p2459 (.cons p340007 .nil))) (by decide +kernel)
private theorem p4435423 : Nat.Prime 4435423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (97, 1), (7621, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p7621 .nil)))) (by decide +kernel)
private theorem p3344308943 : Nat.Prime 3344308943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (4435423, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p4435423 .nil)))) (by decide +kernel)
private theorem row14456 : Covered 14456 14457 :=
  one (certified_pair (j:=14456) (d:=45) p3344308853 p3344308943 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3344771401 : Nat.Prime 3344771401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (19, 1), (181, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p181 (.cons p1621 .nil)))))) (by decide +kernel)
private theorem p3691801 : Nat.Prime 3691801 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 2), (5, 2), (7, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p293 .nil))))) (by decide +kernel)
private theorem p3344771707 : Nat.Prime 3344771707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (3691801, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p3691801 .nil)))) (by decide +kernel)
private theorem row14457 : Covered 14457 14458 :=
  one (certified_pair (j:=14457) (d:=153) p3344771401 p3344771707 (by decide +kernel))
private theorem p7229 : Nat.Prime 7229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p13 (.cons p139 .nil))) (by decide +kernel)
private theorem p14461 : Nat.Prime 14461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p209077139 : Nat.Prime 209077139 :=
  certified_prime (a:=2) (f:=[(2, 1), (7229, 1), (14461, 1)]) (.cons p2 (.cons p7229 (.cons p14461 .nil))) (by decide +kernel)
private theorem p1672617113 : Nat.Prime 1672617113 :=
  certified_prime (a:=3) (f:=[(2, 3), (209077139, 1)]) (.cons p2 (.cons p209077139 .nil)) (by decide +kernel)
private theorem p3345234227 : Nat.Prime 3345234227 :=
  certified_prime (a:=2) (f:=[(2, 1), (1672617113, 1)]) (.cons p2 (.cons p1672617113 .nil)) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3345234257 : Nat.Prime 3345234257 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (13, 1), (739, 1), (3109, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p739 (.cons p3109 .nil))))) (by decide +kernel)
private theorem row14458 : Covered 14458 14459 :=
  one (certified_pair (j:=14458) (d:=15) p3345234227 p3345234257 (by decide +kernel))
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p545257 : Nat.Prime 545257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (7573, 1)]) (.cons p2 (.cons p3 (.cons p7573 .nil))) (by decide +kernel)
private theorem p3345696953 : Nat.Prime 3345696953 :=
  certified_prime (a:=23) (f:=[(2, 3), (13, 1), (59, 1), (545257, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p545257 .nil)))) (by decide +kernel)
private theorem p3345696971 : Nat.Prime 3345696971 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (11, 1), (251, 1), (2473, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p251 (.cons p2473 .nil)))))) (by decide +kernel)
private theorem row14459 : Covered 14459 14460 :=
  one (certified_pair (j:=14459) (d:=9) p3345696953 p3345696971 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p401507 : Nat.Prime 401507 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p241 .nil)))) (by decide +kernel)
private theorem p3346159339 : Nat.Prime 3346159339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (463, 1), (401507, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p401507 .nil)))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p14143 : Nat.Prime 14143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p2357 .nil))) (by decide +kernel)
private theorem p84859 : Nat.Prime 84859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (14143, 1)]) (.cons p2 (.cons p3 (.cons p14143 .nil))) (by decide +kernel)
private theorem p3346160089 : Nat.Prime 3346160089 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (31, 1), (53, 1), (84859, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p84859 .nil))))) (by decide +kernel)
private theorem row14460 : Covered 14460 14461 :=
  one (certified_pair (j:=14460) (d:=375) p3346159339 p3346160089 (by decide +kernel))
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p3346622219 : Nat.Prime 3346622219 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (1019, 1), (9833, 1)]) (.cons p2 (.cons p167 (.cons p1019 (.cons p9833 .nil)))) (by decide +kernel)
private theorem p4268651 : Nat.Prime 4268651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (59, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p8537303 : Nat.Prime 8537303 :=
  certified_prime (a:=5) (f:=[(2, 1), (4268651, 1)]) (.cons p2 (.cons p4268651 .nil)) (by decide +kernel)
private theorem p3346622777 : Nat.Prime 3346622777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (8537303, 1)]) (.cons p2 (.cons p7 (.cons p8537303 .nil))) (by decide +kernel)
private theorem row14461 : Covered 14461 14462 :=
  one (certified_pair (j:=14461) (d:=279) p3346622219 p3346622777 (by decide +kernel))
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p418909 : Nat.Prime 418909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4987 .nil)))) (by decide +kernel)
private theorem p3347082911 : Nat.Prime 3347082911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (47, 1), (418909, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p47 (.cons p418909 .nil))))) (by decide +kernel)
private theorem p57223 : Nat.Prime 57223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3347087717 : Nat.Prime 3347087717 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (2089, 1), (57223, 1)]) (.cons p2 (.cons p7 (.cons p2089 (.cons p57223 .nil)))) (by decide +kernel)
private theorem row14462 : Covered 14462 14463 :=
  one (certified_pair (j:=14462) (d:=2403) p3347082911 p3347087717 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4258967 : Nat.Prime 4258967 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (73, 1), (941, 1)]) (.cons p2 (.cons p31 (.cons p73 (.cons p941 .nil)))) (by decide +kernel)
private theorem p3347548063 : Nat.Prime 3347548063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (131, 1), (4258967, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p4258967 .nil)))) (by decide +kernel)
private theorem p7970353 : Nat.Prime 7970353 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (53, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p241 .nil))))) (by decide +kernel)
private theorem p3347548261 : Nat.Prime 3347548261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (7970353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p7970353 .nil))))) (by decide +kernel)
private theorem row14463 : Covered 14463 14464 :=
  one (certified_pair (j:=14463) (d:=99) p3347548063 p3347548261 (by decide +kernel))
private theorem p42071 : Nat.Prime 42071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p3348010181 : Nat.Prime 3348010181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (23, 1), (173, 1), (42071, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p173 (.cons p42071 .nil))))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p3348011903 : Nat.Prime 3348011903 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (1483, 1), (4723, 1)]) (.cons p2 (.cons p239 (.cons p1483 (.cons p4723 .nil)))) (by decide +kernel)
private theorem row14464 : Covered 14464 14465 :=
  one (certified_pair (j:=14464) (d:=861) p3348010181 p3348011903 (by decide +kernel))
private theorem p59794177 : Nat.Prime 59794177 :=
  certified_prime (a:=23) (f:=[(2, 8), (3, 1), (13, 1), (53, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p113 .nil))))) (by decide +kernel)
private theorem p239176709 : Nat.Prime 239176709 :=
  certified_prime (a:=2) (f:=[(2, 2), (59794177, 1)]) (.cons p2 (.cons p59794177 .nil)) (by decide +kernel)
private theorem p3348473927 : Nat.Prime 3348473927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (239176709, 1)]) (.cons p2 (.cons p7 (.cons p239176709 .nil))) (by decide +kernel)
private theorem p17389 : Nat.Prime 17389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p69557 : Nat.Prime 69557 :=
  certified_prime (a:=2) (f:=[(2, 2), (17389, 1)]) (.cons p2 (.cons p17389 .nil)) (by decide +kernel)
private theorem p3348473981 : Nat.Prime 3348473981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (83, 1), (69557, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p83 (.cons p69557 .nil))))) (by decide +kernel)
private theorem row14465 : Covered 14465 14466 :=
  one (certified_pair (j:=14465) (d:=27) p3348473927 p3348473981 (by decide +kernel))
private theorem p26981 : Nat.Prime 26981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3348935683 : Nat.Prime 3348935683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (151, 1), (26981, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p151 (.cons p26981 .nil))))) (by decide +kernel)
private theorem p3348938113 : Nat.Prime 3348938113 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (13, 1), (157, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p157 (.cons p4273 .nil))))) (by decide +kernel)
private theorem row14466 : Covered 14466 14467 :=
  one (certified_pair (j:=14466) (d:=1215) p3348935683 p3348938113 (by decide +kernel))
private theorem p25037 : Nat.Prime 25037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (569, 1)]) (.cons p2 (.cons p11 (.cons p569 .nil))) (by decide +kernel)
private theorem p66889 : Nat.Prime 66889 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p3349399787 : Nat.Prime 3349399787 :=
  certified_prime (a:=2) (f:=[(2, 1), (25037, 1), (66889, 1)]) (.cons p2 (.cons p25037 (.cons p66889 .nil))) (by decide +kernel)
private theorem p24781 : Nat.Prime 24781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p3349399961 : Nat.Prime 3349399961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (31, 1), (109, 1), (24781, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p109 (.cons p24781 .nil))))) (by decide +kernel)
private theorem row14467 : Covered 14467 14468 :=
  one (certified_pair (j:=14467) (d:=87) p3349399787 p3349399961 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p43943 : Nat.Prime 43943 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p127 (.cons p173 .nil))) (by decide +kernel)
private theorem p3349862777 : Nat.Prime 3349862777 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (733, 1), (43943, 1)]) (.cons p2 (.cons p13 (.cons p733 (.cons p43943 .nil)))) (by decide +kernel)
private theorem p31602481 : Nat.Prime 31602481 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (13, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p1447 .nil)))))) (by decide +kernel)
private theorem p3349862987 : Nat.Prime 3349862987 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (31602481, 1)]) (.cons p2 (.cons p53 (.cons p31602481 .nil))) (by decide +kernel)
private theorem row14468 : Covered 14468 14469 :=
  one (certified_pair (j:=14468) (d:=105) p3349862777 p3349862987 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6136127 : Nat.Prime 6136127 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (113, 1), (1429, 1)]) (.cons p2 (.cons p19 (.cons p113 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p3350325343 : Nat.Prime 3350325343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (6136127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p6136127 .nil))))) (by decide +kernel)
private theorem p25673 : Nat.Prime 25673 :=
  certified_prime (a:=3) (f:=[(2, 3), (3209, 1)]) (.cons p2 (.cons p3209 .nil)) (by decide +kernel)
private theorem p3350326501 : Nat.Prime 3350326501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 3), (29, 1), (25673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p25673 .nil))))) (by decide +kernel)
private theorem row14469 : Covered 14469 14470 :=
  one (certified_pair (j:=14469) (d:=579) p3350325343 p3350326501 (by decide +kernel))
private theorem p79493 : Nat.Prime 79493 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p3350788937 : Nat.Prime 3350788937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (479, 1), (79493, 1)]) (.cons p2 (.cons p11 (.cons p479 (.cons p79493 .nil)))) (by decide +kernel)
private theorem p47161 : Nat.Prime 47161 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3350789051 : Nat.Prime 3350789051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (29, 1), (47161, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p47161 .nil))))) (by decide +kernel)
private theorem row14470 : Covered 14470 14471 :=
  one (certified_pair (j:=14470) (d:=57) p3350788937 p3350789051 (by decide +kernel))
private theorem p152329633 : Nat.Prime 152329633 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 2), (13, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p47 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p3351251927 : Nat.Prime 3351251927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (152329633, 1)]) (.cons p2 (.cons p11 (.cons p152329633 .nil))) (by decide +kernel)
private theorem p9206737 : Nat.Prime 9206737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p3351252269 : Nat.Prime 3351252269 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (9206737, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p9206737 .nil)))) (by decide +kernel)
private theorem row14471 : Covered 14471 14472 :=
  one (certified_pair (j:=14471) (d:=171) p3351251927 p3351252269 (by decide +kernel))
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p13597 : Nat.Prime 13597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p3351714889 : Nat.Prime 3351714889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (10271, 1), (13597, 1)]) (.cons p2 (.cons p3 (.cons p10271 (.cons p13597 .nil)))) (by decide +kernel)
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p19157 : Nat.Prime 19157 :=
  certified_prime (a:=2) (f:=[(2, 2), (4789, 1)]) (.cons p2 (.cons p4789 .nil)) (by decide +kernel)
private theorem p574711 : Nat.Prime 574711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19157 .nil)))) (by decide +kernel)
private theorem p3448267 : Nat.Prime 3448267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (574711, 1)]) (.cons p2 (.cons p3 (.cons p574711 .nil))) (by decide +kernel)
private theorem p62068807 : Nat.Prime 62068807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (3448267, 1)]) (.cons p2 (.cons p3 (.cons p3448267 .nil))) (by decide +kernel)
private theorem p3351715579 : Nat.Prime 3351715579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (62068807, 1)]) (.cons p2 (.cons p3 (.cons p62068807 .nil))) (by decide +kernel)
private theorem row14472 : Covered 14472 14473 :=
  one (certified_pair (j:=14472) (d:=345) p3351714889 p3351715579 (by decide +kernel))
private theorem p14574683 : Nat.Prime 14574683 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (359, 1), (383, 1)]) (.cons p2 (.cons p53 (.cons p359 (.cons p383 .nil)))) (by decide +kernel)
private theorem p3352177091 : Nat.Prime 3352177091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (14574683, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p14574683 .nil)))) (by decide +kernel)
private theorem p20333 : Nat.Prime 20333 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3352179713 : Nat.Prime 3352179713 :=
  certified_prime (a:=3) (f:=[(2, 10), (7, 1), (23, 1), (20333, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p20333 .nil)))) (by decide +kernel)
private theorem row14473 : Covered 14473 14474 :=
  one (certified_pair (j:=14473) (d:=1311) p3352177091 p3352179713 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p264029 : Nat.Prime 264029 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (443, 1)]) (.cons p2 (.cons p149 (.cons p443 .nil))) (by decide +kernel)
private theorem p3352640243 : Nat.Prime 3352640243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (907, 1), (264029, 1)]) (.cons p2 (.cons p7 (.cons p907 (.cons p264029 .nil)))) (by decide +kernel)
private theorem p687017 : Nat.Prime 687017 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p211 .nil)))) (by decide +kernel)
private theorem p3352642961 : Nat.Prime 3352642961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (61, 1), (687017, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p687017 .nil)))) (by decide +kernel)
private theorem row14474 : Covered 14474 14475 :=
  one (certified_pair (j:=14474) (d:=1359) p3352640243 p3352642961 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p15523633 : Nat.Prime 15523633 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p186283597 : Nat.Prime 186283597 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (15523633, 1)]) (.cons p2 (.cons p3 (.cons p15523633 .nil))) (by decide +kernel)
private theorem p3353104747 : Nat.Prime 3353104747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (186283597, 1)]) (.cons p2 (.cons p3 (.cons p186283597 .nil))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p2540231 : Nat.Prime 2540231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (3299, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p3299 .nil))))) (by decide +kernel)
private theorem p3353104921 : Nat.Prime 3353104921 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (2540231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2540231 .nil))))) (by decide +kernel)
private theorem row14475 : Covered 14475 14476 :=
  one (certified_pair (j:=14475) (d:=87) p3353104747 p3353104921 (by decide +kernel))
private theorem p11161 : Nat.Prime 11161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3353567993 : Nat.Prime 3353567993 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 2), (71, 1), (11161, 1)]) (.cons p2 (.cons p23 (.cons p71 (.cons p11161 .nil)))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p15299 : Nat.Prime 15299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7649, 1)]) (.cons p2 (.cons p7649 .nil)) (by decide +kernel)
private theorem p122393 : Nat.Prime 122393 :=
  certified_prime (a:=3) (f:=[(2, 3), (15299, 1)]) (.cons p2 (.cons p15299 .nil)) (by decide +kernel)
private theorem p1676784101 : Nat.Prime 1676784101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (137, 1), (122393, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p122393 .nil)))) (by decide +kernel)
private theorem p3353568203 : Nat.Prime 3353568203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1676784101, 1)]) (.cons p2 (.cons p1676784101 .nil)) (by decide +kernel)
private theorem row14476 : Covered 14476 14477 :=
  one (certified_pair (j:=14476) (d:=105) p3353567993 p3353568203 (by decide +kernel))
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p113557 : Nat.Prime 113557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (9463, 1)]) (.cons p2 (.cons p3 (.cons p9463 .nil))) (by decide +kernel)
private theorem p454229 : Nat.Prime 454229 :=
  certified_prime (a:=2) (f:=[(2, 2), (113557, 1)]) (.cons p2 (.cons p113557 .nil)) (by decide +kernel)
private theorem p908459 : Nat.Prime 908459 :=
  certified_prime (a:=2) (f:=[(2, 1), (454229, 1)]) (.cons p2 (.cons p454229 .nil)) (by decide +kernel)
private theorem p3354030629 : Nat.Prime 3354030629 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (71, 1), (908459, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p908459 .nil)))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p276781 : Nat.Prime 276781 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p659 .nil))))) (by decide +kernel)
private theorem p3354032159 : Nat.Prime 3354032159 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1), (276781, 1)]) (.cons p2 (.cons p73 (.cons p83 (.cons p276781 .nil)))) (by decide +kernel)
private theorem row14477 : Covered 14477 14478 :=
  one (certified_pair (j:=14477) (d:=765) p3354030629 p3354032159 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p138799 : Nat.Prime 138799 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p701 .nil)))) (by decide +kernel)
private theorem p3354494233 : Nat.Prime 3354494233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (53, 1), (138799, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 (.cons p138799 .nil))))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p3388379 : Nat.Prime 3388379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (173, 1), (1399, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p1399 .nil)))) (by decide +kernel)
private theorem p3354495211 : Nat.Prime 3354495211 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (3388379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3388379 .nil))))) (by decide +kernel)
private theorem row14478 : Covered 14478 14479 :=
  one (certified_pair (j:=14478) (d:=489) p3354494233 p3354495211 (by decide +kernel))
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3354957731 : Nat.Prime 3354957731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (127, 1), (389, 1), (6791, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p389 (.cons p6791 .nil))))) (by decide +kernel)
private theorem p24473 : Nat.Prime 24473 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p881029 : Nat.Prime 881029 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (24473, 1)]) (.cons p2 (.cons p3 (.cons p24473 .nil))) (by decide +kernel)
private theorem p3354958433 : Nat.Prime 3354958433 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (17, 1), (881029, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p881029 .nil)))) (by decide +kernel)
private theorem row14479 : Covered 14479 14480 :=
  one (certified_pair (j:=14479) (d:=351) p3354957731 p3354958433 (by decide +kernel))
private theorem p3355421441 : Nat.Prime 3355421441 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (7, 1), (181, 1), (2069, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 (.cons p2069 .nil))))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p25040459 : Nat.Prime 25040459 :=
  certified_prime (a:=2) (f:=[(2, 1), (691, 1), (18119, 1)]) (.cons p2 (.cons p691 (.cons p18119 .nil))) (by decide +kernel)
private theorem p3355421507 : Nat.Prime 3355421507 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (25040459, 1)]) (.cons p2 (.cons p67 (.cons p25040459 .nil))) (by decide +kernel)
private theorem row14480 : Covered 14480 14481 :=
  one (certified_pair (j:=14480) (d:=33) p3355421441 p3355421507 (by decide +kernel))
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p954461 : Nat.Prime 954461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (3671, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3671 .nil)))) (by decide +kernel)
private theorem p3355884877 : Nat.Prime 3355884877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1), (954461, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p954461 .nil)))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3355884919 : Nat.Prime 3355884919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 5), (19, 1), (227, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p227 (.cons p1601 .nil))))) (by decide +kernel)
private theorem row14481 : Covered 14481 14482 :=
  one (certified_pair (j:=14481) (d:=21) p3355884877 p3355884919 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p50311 : Nat.Prime 50311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p43 .nil))))) (by decide +kernel)
private theorem p27067319 : Nat.Prime 27067319 :=
  certified_prime (a:=11) (f:=[(2, 1), (269, 1), (50311, 1)]) (.cons p2 (.cons p269 (.cons p50311 .nil))) (by decide +kernel)
private theorem p1678173779 : Nat.Prime 1678173779 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (27067319, 1)]) (.cons p2 (.cons p31 (.cons p27067319 .nil))) (by decide +kernel)
private theorem p3356347559 : Nat.Prime 3356347559 :=
  certified_prime (a:=11) (f:=[(2, 1), (1678173779, 1)]) (.cons p2 (.cons p1678173779 .nil)) (by decide +kernel)
private theorem p3356349149 : Nat.Prime 3356349149 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (211, 2), (401, 1)]) (.cons p2 (.cons p47 (.cons p211 (.cons p401 .nil)))) (by decide +kernel)
private theorem row14482 : Covered 14482 14483 :=
  one (certified_pair (j:=14482) (d:=795) p3356347559 p3356349149 (by decide +kernel))
private theorem p638177 : Nat.Prime 638177 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1678405511 : Nat.Prime 1678405511 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (263, 1), (638177, 1)]) (.cons p2 (.cons p5 (.cons p263 (.cons p638177 .nil)))) (by decide +kernel)
private theorem p3356811023 : Nat.Prime 3356811023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1678405511, 1)]) (.cons p2 (.cons p1678405511 .nil)) (by decide +kernel)
private theorem p723451 : Nat.Prime 723451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p167840633 : Nat.Prime 167840633 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (723451, 1)]) (.cons p2 (.cons p29 (.cons p723451 .nil))) (by decide +kernel)
private theorem p3356812661 : Nat.Prime 3356812661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (167840633, 1)]) (.cons p2 (.cons p5 (.cons p167840633 .nil))) (by decide +kernel)
private theorem row14483 : Covered 14483 14484 :=
  one (certified_pair (j:=14483) (d:=819) p3356811023 p3356812661 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3357275221 : Nat.Prime 3357275221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (743, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p743 (.cons p1931 .nil)))))) (by decide +kernel)
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p79935131 : Nat.Prime 79935131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (13711, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p13711 .nil))))) (by decide +kernel)
private theorem p3357275503 : Nat.Prime 3357275503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (79935131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79935131 .nil)))) (by decide +kernel)
private theorem row14484 : Covered 14484 14485 :=
  one (certified_pair (j:=14484) (d:=141) p3357275221 p3357275503 (by decide +kernel))
private theorem p91867 : Nat.Prime 91867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p251 .nil)))) (by decide +kernel)
private theorem p3357738851 : Nat.Prime 3357738851 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (17, 1), (43, 1), (91867, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p91867 .nil))))) (by decide +kernel)
private theorem p290663 : Nat.Prime 290663 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (7649, 1)]) (.cons p2 (.cons p19 (.cons p7649 .nil))) (by decide +kernel)
private theorem p3357738977 : Nat.Prime 3357738977 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 2), (290663, 1)]) (.cons p2 (.cons p19 (.cons p290663 .nil))) (by decide +kernel)
private theorem row14485 : Covered 14485 14486 :=
  one (certified_pair (j:=14485) (d:=63) p3357738851 p3357738977 (by decide +kernel))
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p3358202417 : Nat.Prime 3358202417 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (1117, 1), (4583, 1)]) (.cons p2 (.cons p41 (.cons p1117 (.cons p4583 .nil)))) (by decide +kernel)
private theorem p7829 : Nat.Prime 7829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p19 (.cons p103 .nil))) (by decide +kernel)
private theorem p1679101289 : Nat.Prime 1679101289 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (83, 1), (7829, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p83 (.cons p7829 .nil))))) (by decide +kernel)
private theorem p3358202579 : Nat.Prime 3358202579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1679101289, 1)]) (.cons p2 (.cons p1679101289 .nil)) (by decide +kernel)
private theorem row14486 : Covered 14486 14487 :=
  one (certified_pair (j:=14486) (d:=81) p3358202417 p3358202579 (by decide +kernel))
private theorem p82223 : Nat.Prime 82223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (839, 1)]) (.cons p2 (.cons p7 (.cons p839 .nil))) (by decide +kernel)
private theorem p164447 : Nat.Prime 164447 :=
  certified_prime (a:=5) (f:=[(2, 1), (82223, 1)]) (.cons p2 (.cons p82223 .nil)) (by decide +kernel)
private theorem p3358665529 : Nat.Prime 3358665529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (23, 1), (37, 1), (164447, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p164447 .nil))))) (by decide +kernel)
private theorem p21839 : Nat.Prime 21839 :=
  certified_prime (a:=11) (f:=[(2, 1), (61, 1), (179, 1)]) (.cons p2 (.cons p61 (.cons p179 .nil))) (by decide +kernel)
private theorem p1048273 : Nat.Prime 1048273 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (21839, 1)]) (.cons p2 (.cons p3 (.cons p21839 .nil))) (by decide +kernel)
private theorem p559777783 : Nat.Prime 559777783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (89, 1), (1048273, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1048273 .nil)))) (by decide +kernel)
private theorem p3358666699 : Nat.Prime 3358666699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (559777783, 1)]) (.cons p2 (.cons p3 (.cons p559777783 .nil))) (by decide +kernel)
private theorem row14487 : Covered 14487 14488 :=
  one (certified_pair (j:=14487) (d:=585) p3358665529 p3358666699 (by decide +kernel))
private theorem p179479 : Nat.Prime 179479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1679564483 : Nat.Prime 1679564483 :=
  certified_prime (a:=2) (f:=[(2, 1), (4679, 1), (179479, 1)]) (.cons p2 (.cons p4679 (.cons p179479 .nil))) (by decide +kernel)
private theorem p3359128967 : Nat.Prime 3359128967 :=
  certified_prime (a:=5) (f:=[(2, 1), (1679564483, 1)]) (.cons p2 (.cons p1679564483 .nil)) (by decide +kernel)
private theorem p10247 : Nat.Prime 10247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p47 (.cons p109 .nil))) (by decide +kernel)
private theorem p839782639 : Nat.Prime 839782639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (29, 1), (157, 1), (10247, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p157 (.cons p10247 .nil))))) (by decide +kernel)
private theorem p3359130557 : Nat.Prime 3359130557 :=
  certified_prime (a:=2) (f:=[(2, 2), (839782639, 1)]) (.cons p2 (.cons p839782639 .nil)) (by decide +kernel)
private theorem row14488 : Covered 14488 14489 :=
  one (certified_pair (j:=14488) (d:=795) p3359128967 p3359130557 (by decide +kernel))
private theorem p3359593301 : Nat.Prime 3359593301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (19, 1), (41, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p41 (.cons p61 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12084869 : Nat.Prime 12084869 :=
  certified_prime (a:=2) (f:=[(2, 2), (907, 1), (3331, 1)]) (.cons p2 (.cons p907 (.cons p3331 .nil))) (by decide +kernel)
private theorem p3359593583 : Nat.Prime 3359593583 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (12084869, 1)]) (.cons p2 (.cons p139 (.cons p12084869 .nil))) (by decide +kernel)
private theorem row14489 : Covered 14489 14490 :=
  one (certified_pair (j:=14489) (d:=141) p3359593301 p3359593583 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p10566217 : Nat.Prime 10566217 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (101, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p3360057007 : Nat.Prime 3360057007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (10566217, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p10566217 .nil)))) (by decide +kernel)
private theorem p933349 : Nat.Prime 933349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (31, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p193 .nil))))) (by decide +kernel)
private theorem p3733397 : Nat.Prime 3733397 :=
  certified_prime (a:=2) (f:=[(2, 2), (933349, 1)]) (.cons p2 (.cons p933349 .nil)) (by decide +kernel)
private theorem p3360057301 : Nat.Prime 3360057301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (3733397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3733397 .nil)))) (by decide +kernel)
private theorem row14490 : Covered 14490 14491 :=
  one (certified_pair (j:=14490) (d:=147) p3360057007 p3360057301 (by decide +kernel))
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p3360520589 : Nat.Prime 3360520589 :=
  certified_prime (a:=2) (f:=[(2, 2), (281, 1), (647, 1), (4621, 1)]) (.cons p2 (.cons p281 (.cons p647 (.cons p4621 .nil)))) (by decide +kernel)
private theorem p54941 : Nat.Prime 54941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3360521207 : Nat.Prime 3360521207 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (257, 1), (54941, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p257 (.cons p54941 .nil))))) (by decide +kernel)
private theorem row14491 : Covered 14491 14492 :=
  one (certified_pair (j:=14491) (d:=309) p3360520589 p3360521207 (by decide +kernel))
private theorem p129209 : Nat.Prime 129209 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (521, 1)]) (.cons p2 (.cons p31 (.cons p521 .nil))) (by decide +kernel)
private theorem p3360984509 : Nat.Prime 3360984509 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (929, 1), (129209, 1)]) (.cons p2 (.cons p7 (.cons p929 (.cons p129209 .nil)))) (by decide +kernel)
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p95651 : Nat.Prime 95651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1913, 1)]) (.cons p2 (.cons p5 (.cons p1913 .nil))) (by decide +kernel)
private theorem p3360984839 : Nat.Prime 3360984839 :=
  certified_prime (a:=7) (f:=[(2, 1), (17569, 1), (95651, 1)]) (.cons p2 (.cons p17569 (.cons p95651 .nil))) (by decide +kernel)
private theorem row14492 : Covered 14492 14493 :=
  one (certified_pair (j:=14492) (d:=165) p3360984509 p3360984839 (by decide +kernel))
private theorem p3361448347 : Nat.Prime 3361448347 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (191, 1), (317, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p191 (.cons p317 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p47737 : Nat.Prime 47737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p140060359 : Nat.Prime 140060359 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 2), (163, 1), (47737, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p47737 .nil)))) (by decide +kernel)
private theorem p3361448617 : Nat.Prime 3361448617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (140060359, 1)]) (.cons p2 (.cons p3 (.cons p140060359 .nil))) (by decide +kernel)
private theorem row14493 : Covered 14493 14494 :=
  one (certified_pair (j:=14493) (d:=135) p3361448347 p3361448617 (by decide +kernel))
private theorem p840478033 : Nat.Prime 840478033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (179, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p3623 .nil)))) (by decide +kernel)
private theorem p3361912133 : Nat.Prime 3361912133 :=
  certified_prime (a:=2) (f:=[(2, 2), (840478033, 1)]) (.cons p2 (.cons p840478033 .nil)) (by decide +kernel)
private theorem p368227 : Nat.Prime 368227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (2273, 1)]) (.cons p2 (.cons p3 (.cons p2273 .nil))) (by decide +kernel)
private theorem p3361912511 : Nat.Prime 3361912511 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (11, 1), (83, 1), (368227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p368227 .nil))))) (by decide +kernel)
private theorem row14494 : Covered 14494 14495 :=
  one (certified_pair (j:=14494) (d:=189) p3361912133 p3361912511 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p71861 : Nat.Prime 71861 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (3593, 1)]) (.cons p2 (.cons p5 (.cons p3593 .nil))) (by decide +kernel)
private theorem p3362376191 : Nat.Prime 3362376191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (4679, 1), (71861, 1)]) (.cons p2 (.cons p5 (.cons p4679 (.cons p71861 .nil)))) (by decide +kernel)
private theorem p3362376197 : Nat.Prime 3362376197 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 2), (367, 2)]) (.cons p2 (.cons p79 (.cons p367 .nil))) (by decide +kernel)
private theorem row14495 : Covered 14495 14496 :=
  one (certified_pair (j:=14495) (d:=3) p3362376191 p3362376197 (by decide +kernel))
private theorem p8641 : Nat.Prime 8641 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p708563 : Nat.Prime 708563 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (8641, 1)]) (.cons p2 (.cons p41 (.cons p8641 .nil))) (by decide +kernel)
private theorem p3362839999 : Nat.Prime 3362839999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (113, 1), (708563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p708563 .nil))))) (by decide +kernel)
private theorem p42641 : Nat.Prime 42641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p9039893 : Nat.Prime 9039893 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (42641, 1)]) (.cons p2 (.cons p53 (.cons p42641 .nil))) (by decide +kernel)
private theorem p3362840197 : Nat.Prime 3362840197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (9039893, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p9039893 .nil)))) (by decide +kernel)
private theorem row14496 : Covered 14496 14497 :=
  one (certified_pair (j:=14496) (d:=99) p3362839999 p3362840197 (by decide +kernel))
private theorem p23929 : Nat.Prime 23929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p95717 : Nat.Prime 95717 :=
  certified_prime (a:=2) (f:=[(2, 2), (23929, 1)]) (.cons p2 (.cons p23929 .nil)) (by decide +kernel)
private theorem p3363303947 : Nat.Prime 3363303947 :=
  certified_prime (a:=2) (f:=[(2, 1), (17569, 1), (95717, 1)]) (.cons p2 (.cons p17569 (.cons p95717 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p7643873 : Nat.Prime 7643873 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1), (4507, 1)]) (.cons p2 (.cons p53 (.cons p4507 .nil))) (by decide +kernel)
private theorem p3363304121 : Nat.Prime 3363304121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (7643873, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7643873 .nil)))) (by decide +kernel)
private theorem row14497 : Covered 14497 14498 :=
  one (certified_pair (j:=14497) (d:=87) p3363303947 p3363304121 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p52558873 : Nat.Prime 52558873 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (151, 1), (14503, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p14503 .nil)))) (by decide +kernel)
private theorem p3363767873 : Nat.Prime 3363767873 :=
  certified_prime (a:=3) (f:=[(2, 6), (52558873, 1)]) (.cons p2 (.cons p52558873 .nil)) (by decide +kernel)
private theorem p28031401 : Nat.Prime 28031401 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 2), (29, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p179 .nil))))) (by decide +kernel)
private theorem p336376813 : Nat.Prime 336376813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (28031401, 1)]) (.cons p2 (.cons p3 (.cons p28031401 .nil))) (by decide +kernel)
private theorem p3363768131 : Nat.Prime 3363768131 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (336376813, 1)]) (.cons p2 (.cons p5 (.cons p336376813 .nil))) (by decide +kernel)
private theorem row14498 : Covered 14498 14499 :=
  one (certified_pair (j:=14498) (d:=129) p3363767873 p3363768131 (by decide +kernel))
private theorem p2437849 : Nat.Prime 2437849 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 2), (691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p691 .nil)))) (by decide +kernel)
private theorem p3364231621 : Nat.Prime 3364231621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (2437849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p2437849 .nil))))) (by decide +kernel)
private theorem p75853 : Nat.Prime 75853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p26700257 : Nat.Prime 26700257 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (75853, 1)]) (.cons p2 (.cons p11 (.cons p75853 .nil))) (by decide +kernel)
private theorem p3364232383 : Nat.Prime 3364232383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (26700257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26700257 .nil)))) (by decide +kernel)
private theorem row14499 : Covered 14499 14500 :=
  one (certified_pair (j:=14499) (d:=381) p3364231621 p3364232383 (by decide +kernel))
private theorem p615343 : Nat.Prime 615343 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1682347763 : Nat.Prime 1682347763 :=
  certified_prime (a:=2) (f:=[(2, 1), (1367, 1), (615343, 1)]) (.cons p2 (.cons p1367 (.cons p615343 .nil))) (by decide +kernel)
private theorem p3364695527 : Nat.Prime 3364695527 :=
  certified_prime (a:=5) (f:=[(2, 1), (1682347763, 1)]) (.cons p2 (.cons p1682347763 .nil)) (by decide +kernel)
private theorem p1587121 : Nat.Prime 1587121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p389 .nil))))) (by decide +kernel)
private theorem p168234827 : Nat.Prime 168234827 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (1587121, 1)]) (.cons p2 (.cons p53 (.cons p1587121 .nil))) (by decide +kernel)
private theorem p3364696541 : Nat.Prime 3364696541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (168234827, 1)]) (.cons p2 (.cons p5 (.cons p168234827 .nil))) (by decide +kernel)
private theorem row14500 : Covered 14500 14501 :=
  one (certified_pair (j:=14500) (d:=507) p3364695527 p3364696541 (by decide +kernel))
private theorem p30046069 : Nat.Prime 30046069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (19, 1), (31, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p31 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p3365159729 : Nat.Prime 3365159729 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (30046069, 1)]) (.cons p2 (.cons p7 (.cons p30046069 .nil))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p20272051 : Nat.Prime 20272051 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2371 .nil))))) (by decide +kernel)
private theorem p3365160467 : Nat.Prime 3365160467 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (20272051, 1)]) (.cons p2 (.cons p83 (.cons p20272051 .nil))) (by decide +kernel)
private theorem row14501 : Covered 14501 14502 :=
  one (certified_pair (j:=14501) (d:=369) p3365159729 p3365160467 (by decide +kernel))
private theorem p126851 : Nat.Prime 126851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (43, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p253703 : Nat.Prime 253703 :=
  certified_prime (a:=5) (f:=[(2, 1), (126851, 1)]) (.cons p2 (.cons p126851 .nil)) (by decide +kernel)
private theorem p3365623999 : Nat.Prime 3365623999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (67, 1), (253703, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p253703 .nil))))) (by decide +kernel)
private theorem p3365624389 : Nat.Prime 3365624389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 3), (787, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p787 (.cons p1039 .nil))))) (by decide +kernel)
private theorem row14502 : Covered 14502 14503 :=
  one (certified_pair (j:=14502) (d:=195) p3365623999 p3365624389 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p8091557 : Nat.Prime 8091557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (173, 1), (1063, 1)]) (.cons p2 (.cons p11 (.cons p173 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p3366087713 : Nat.Prime 3366087713 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (8091557, 1)]) (.cons p2 (.cons p13 (.cons p8091557 .nil))) (by decide +kernel)
private theorem p2052493 : Nat.Prime 2052493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (59, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p223 .nil))))) (by decide +kernel)
private theorem p8209973 : Nat.Prime 8209973 :=
  certified_prime (a:=2) (f:=[(2, 2), (2052493, 1)]) (.cons p2 (.cons p2052493 .nil)) (by decide +kernel)
private theorem p3366088931 : Nat.Prime 3366088931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (8209973, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p8209973 .nil)))) (by decide +kernel)
private theorem row14503 : Covered 14503 14504 :=
  one (certified_pair (j:=14503) (d:=609) p3366087713 p3366088931 (by decide +kernel))
private theorem p8292001 : Nat.Prime 8292001 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 3), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p3366552407 : Nat.Prime 3366552407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (8292001, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p8292001 .nil)))) (by decide +kernel)
private theorem p34651 : Nat.Prime 34651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p3366552557 : Nat.Prime 3366552557 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (227, 1), (34651, 1)]) (.cons p2 (.cons p107 (.cons p227 (.cons p34651 .nil)))) (by decide +kernel)
private theorem row14504 : Covered 14504 14505 :=
  one (certified_pair (j:=14504) (d:=75) p3366552407 p3366552557 (by decide +kernel))
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p38167 : Nat.Prime 38167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6361, 1)]) (.cons p2 (.cons p3 (.cons p6361 .nil))) (by decide +kernel)
private theorem p3367016407 : Nat.Prime 3367016407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 2), (29, 1), (38167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p38167 .nil))))) (by decide +kernel)
private theorem p471571 : Nat.Prime 471571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1429 .nil))))) (by decide +kernel)
private theorem p3367016941 : Nat.Prime 3367016941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (471571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p471571 .nil)))))) (by decide +kernel)
private theorem row14505 : Covered 14505 14506 :=
  one (certified_pair (j:=14505) (d:=267) p3367016407 p3367016941 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p36603043 : Nat.Prime 36603043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (149, 1), (5849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p5849 .nil))))) (by decide +kernel)
private theorem p1683739979 : Nat.Prime 1683739979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (36603043, 1)]) (.cons p2 (.cons p23 (.cons p36603043 .nil))) (by decide +kernel)
private theorem p3367479959 : Nat.Prime 3367479959 :=
  certified_prime (a:=7) (f:=[(2, 1), (1683739979, 1)]) (.cons p2 (.cons p1683739979 .nil)) (by decide +kernel)
private theorem p841870459 : Nat.Prime 841870459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (13, 2), (139, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p139 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p3367481837 : Nat.Prime 3367481837 :=
  certified_prime (a:=2) (f:=[(2, 2), (841870459, 1)]) (.cons p2 (.cons p841870459 .nil)) (by decide +kernel)
private theorem row14506 : Covered 14506 14507 :=
  one (certified_pair (j:=14506) (d:=939) p3367479959 p3367481837 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p132263 : Nat.Prime 132263 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (5087, 1)]) (.cons p2 (.cons p13 (.cons p5087 .nil))) (by decide +kernel)
private theorem p841986259 : Nat.Prime 841986259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1061, 1), (132263, 1)]) (.cons p2 (.cons p3 (.cons p1061 (.cons p132263 .nil)))) (by decide +kernel)
private theorem p3367945037 : Nat.Prime 3367945037 :=
  certified_prime (a:=2) (f:=[(2, 2), (841986259, 1)]) (.cons p2 (.cons p841986259 .nil)) (by decide +kernel)
private theorem p17021 : Nat.Prime 17021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3367945271 : Nat.Prime 3367945271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (421, 1), (17021, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p421 (.cons p17021 .nil))))) (by decide +kernel)
private theorem row14507 : Covered 14507 14508 :=
  one (certified_pair (j:=14507) (d:=117) p3367945037 p3367945271 (by decide +kernel))
private theorem p385843 : Nat.Prime 385843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p601 .nil)))) (by decide +kernel)
private theorem p3368409391 : Nat.Prime 3368409391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (97, 1), (385843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p385843 .nil))))) (by decide +kernel)
private theorem p40100113 : Nat.Prime 40100113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 1), (31, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p691 .nil))))) (by decide +kernel)
private theorem p3368409493 : Nat.Prime 3368409493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (40100113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p40100113 .nil)))) (by decide +kernel)
private theorem row14508 : Covered 14508 14509 :=
  one (certified_pair (j:=14508) (d:=51) p3368409391 p3368409493 (by decide +kernel))
private theorem p27763 : Nat.Prime 27763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p661 .nil)))) (by decide +kernel)
private theorem p105277297 : Nat.Prime 105277297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (27763, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p27763 .nil)))) (by decide +kernel)
private theorem p421109189 : Nat.Prime 421109189 :=
  certified_prime (a:=2) (f:=[(2, 2), (105277297, 1)]) (.cons p2 (.cons p105277297 .nil)) (by decide +kernel)
private theorem p3368873513 : Nat.Prime 3368873513 :=
  certified_prime (a:=3) (f:=[(2, 3), (421109189, 1)]) (.cons p2 (.cons p421109189 .nil)) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p160499 : Nat.Prime 160499 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (6173, 1)]) (.cons p2 (.cons p13 (.cons p6173 .nil))) (by decide +kernel)
private theorem p3368874011 : Nat.Prime 3368874011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2099, 1), (160499, 1)]) (.cons p2 (.cons p5 (.cons p2099 (.cons p160499 .nil)))) (by decide +kernel)
private theorem row14509 : Covered 14509 14510 :=
  one (certified_pair (j:=14509) (d:=249) p3368873513 p3368874011 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p838561 : Nat.Prime 838561 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p3369338099 : Nat.Prime 3369338099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1), (838561, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p838561 .nil)))) (by decide +kernel)
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1246057 : Nat.Prime 1246057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (7417, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7417 .nil)))) (by decide +kernel)
private theorem p3369338129 : Nat.Prime 3369338129 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 2), (1246057, 1)]) (.cons p2 (.cons p13 (.cons p1246057 .nil))) (by decide +kernel)
private theorem row14510 : Covered 14510 14511 :=
  one (certified_pair (j:=14510) (d:=15) p3369338099 p3369338129 (by decide +kernel))
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p45191 : Nat.Prime 45191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (4519, 1)]) (.cons p2 (.cons p5 (.cons p4519 .nil))) (by decide +kernel)
private theorem p3369802489 : Nat.Prime 3369802489 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (13, 1), (239, 1), (45191, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p239 (.cons p45191 .nil))))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p3369802507 : Nat.Prime 3369802507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (127, 1), (223, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p223 (.cons p2833 .nil)))))) (by decide +kernel)
private theorem row14511 : Covered 14511 14512 :=
  one (certified_pair (j:=14511) (d:=9) p3369802489 p3369802507 (by decide +kernel))
private theorem p80783 : Nat.Prime 80783 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (239, 1)]) (.cons p2 (.cons p13 (.cons p239 .nil))) (by decide +kernel)
private theorem p3370266761 : Nat.Prime 3370266761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (149, 1), (80783, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p149 (.cons p80783 .nil))))) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p3370267067 : Nat.Prime 3370267067 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (3203, 1), (7207, 1)]) (.cons p2 (.cons p73 (.cons p3203 (.cons p7207 .nil)))) (by decide +kernel)
private theorem row14512 : Covered 14512 14513 :=
  one (certified_pair (j:=14512) (d:=153) p3370266761 p3370267067 (by decide +kernel))
private theorem p34919 : Nat.Prime 34919 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3370731071 : Nat.Prime 3370731071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (197, 1), (34919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197 (.cons p34919 .nil))))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1010411 : Nat.Prime 1010411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p6062467 : Nat.Prime 6062467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1010411, 1)]) (.cons p2 (.cons p3 (.cons p1010411 .nil))) (by decide +kernel)
private theorem p3370731653 : Nat.Prime 3370731653 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (6062467, 1)]) (.cons p2 (.cons p139 (.cons p6062467 .nil))) (by decide +kernel)
private theorem row14513 : Covered 14513 14514 :=
  one (certified_pair (j:=14513) (d:=291) p3370731071 p3370731653 (by decide +kernel))
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p65539 : Nat.Prime 65539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p331 .nil)))) (by decide +kernel)
private theorem p3371195083 : Nat.Prime 3371195083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8573, 1), (65539, 1)]) (.cons p2 (.cons p3 (.cons p8573 (.cons p65539 .nil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p98573 : Nat.Prime 98573 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1297, 1)]) (.cons p2 (.cons p19 (.cons p1297 .nil))) (by decide +kernel)
private theorem p3371196601 : Nat.Prime 3371196601 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (19, 1), (98573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p98573 .nil))))) (by decide +kernel)
private theorem row14514 : Covered 14514 14515 :=
  one (certified_pair (j:=14514) (d:=759) p3371195083 p3371196601 (by decide +kernel))
private theorem p27059 : Nat.Prime 27059 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (163, 1)]) (.cons p2 (.cons p83 (.cons p163 .nil))) (by decide +kernel)
private theorem p31151 : Nat.Prime 31151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3371659637 : Nat.Prime 3371659637 :=
  certified_prime (a:=2) (f:=[(2, 2), (27059, 1), (31151, 1)]) (.cons p2 (.cons p27059 (.cons p31151 .nil))) (by decide +kernel)
private theorem p8527 : Nat.Prime 8527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p39541 : Nat.Prime 39541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p659 .nil)))) (by decide +kernel)
private theorem p3371661071 : Nat.Prime 3371661071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (8527, 1), (39541, 1)]) (.cons p2 (.cons p5 (.cons p8527 (.cons p39541 .nil)))) (by decide +kernel)
private theorem row14515 : Covered 14515 14516 :=
  one (certified_pair (j:=14515) (d:=717) p3371659637 p3371661071 (by decide +kernel))
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p1686062351 : Nat.Prime 1686062351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (449, 1), (10729, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p449 (.cons p10729 .nil))))) (by decide +kernel)
private theorem p3372124703 : Nat.Prime 3372124703 :=
  certified_prime (a:=5) (f:=[(2, 1), (1686062351, 1)]) (.cons p2 (.cons p1686062351 .nil)) (by decide +kernel)
private theorem p3372125093 : Nat.Prime 3372125093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (37, 1), (163, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p163 (.cons p1051 .nil)))))) (by decide +kernel)
private theorem row14516 : Covered 14516 14517 :=
  one (certified_pair (j:=14516) (d:=195) p3372124703 p3372125093 (by decide +kernel))
private theorem p7806919 : Nat.Prime 7806919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (269, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 (.cons p691 .nil))))) (by decide +kernel)
private theorem p3372589009 : Nat.Prime 3372589009 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 3), (7806919, 1)]) (.cons p2 (.cons p3 (.cons p7806919 .nil))) (by decide +kernel)
private theorem p562098323 : Nat.Prime 562098323 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (487, 1), (13421, 1)]) (.cons p2 (.cons p43 (.cons p487 (.cons p13421 .nil)))) (by decide +kernel)
private theorem p3372589939 : Nat.Prime 3372589939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (562098323, 1)]) (.cons p2 (.cons p3 (.cons p562098323 .nil))) (by decide +kernel)
private theorem row14517 : Covered 14517 14518 :=
  one (certified_pair (j:=14517) (d:=465) p3372589009 p3372589939 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p3373053881 : Nat.Prime 3373053881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (1553, 1), (7757, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1553 (.cons p7757 .nil))))) (by decide +kernel)
private theorem p5640559 : Nat.Prime 5640559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p421 .nil)))))) (by decide +kernel)
private theorem p3373054283 : Nat.Prime 3373054283 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (5640559, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p5640559 .nil)))) (by decide +kernel)
private theorem row14518 : Covered 14518 14519 :=
  one (certified_pair (j:=14518) (d:=201) p3373053881 p3373054283 (by decide +kernel))
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p30557 : Nat.Prime 30557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7639, 1)]) (.cons p2 (.cons p7639 .nil)) (by decide +kernel)
private theorem p183343 : Nat.Prime 183343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (30557, 1)]) (.cons p2 (.cons p3 (.cons p30557 .nil))) (by decide +kernel)
private theorem p733373 : Nat.Prime 733373 :=
  certified_prime (a:=2) (f:=[(2, 2), (183343, 1)]) (.cons p2 (.cons p183343 .nil)) (by decide +kernel)
private theorem p1466747 : Nat.Prime 1466747 :=
  certified_prime (a:=2) (f:=[(2, 1), (733373, 1)]) (.cons p2 (.cons p733373 .nil)) (by decide +kernel)
private theorem p3373518101 : Nat.Prime 3373518101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (23, 1), (1466747, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1466747 .nil)))) (by decide +kernel)
private theorem p27283 : Nat.Prime 27283 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p4547 .nil))) (by decide +kernel)
private theorem p109133 : Nat.Prime 109133 :=
  certified_prime (a:=2) (f:=[(2, 2), (27283, 1)]) (.cons p2 (.cons p27283 .nil)) (by decide +kernel)
private theorem p73337377 : Nat.Prime 73337377 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (109133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109133 .nil)))) (by decide +kernel)
private theorem p3373519343 : Nat.Prime 3373519343 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (73337377, 1)]) (.cons p2 (.cons p23 (.cons p73337377 .nil))) (by decide +kernel)
private theorem row14519 : Covered 14519 14520 :=
  one (certified_pair (j:=14519) (d:=621) p3373518101 p3373519343 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p145757 : Nat.Prime 145757 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2803, 1)]) (.cons p2 (.cons p13 (.cons p2803 .nil))) (by decide +kernel)
private theorem p3373983037 : Nat.Prime 3373983037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (643, 1), (145757, 1)]) (.cons p2 (.cons p3 (.cons p643 (.cons p145757 .nil)))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p24317 : Nat.Prime 24317 :=
  certified_prime (a:=2) (f:=[(2, 2), (6079, 1)]) (.cons p2 (.cons p6079 .nil)) (by decide +kernel)
private theorem p3373983751 : Nat.Prime 3373983751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 4), (37, 1), (24317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p24317 .nil))))) (by decide +kernel)
private theorem row14520 : Covered 14520 14521 :=
  one (certified_pair (j:=14520) (d:=357) p3373983037 p3373983751 (by decide +kernel))
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p18413 : Nat.Prime 18413 :=
  certified_prime (a:=2) (f:=[(2, 2), (4603, 1)]) (.cons p2 (.cons p4603 .nil)) (by decide +kernel)
private theorem p441913 : Nat.Prime 441913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (18413, 1)]) (.cons p2 (.cons p3 (.cons p18413 .nil))) (by decide +kernel)
private theorem p3374447669 : Nat.Prime 3374447669 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (83, 1), (441913, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p441913 .nil)))) (by decide +kernel)
private theorem p3062113 : Nat.Prime 3062113 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (167, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p191 .nil)))) (by decide +kernel)
private theorem p3374448527 : Nat.Prime 3374448527 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (3062113, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p3062113 .nil)))) (by decide +kernel)
private theorem row14521 : Covered 14521 14522 :=
  one (certified_pair (j:=14521) (d:=429) p3374447669 p3374448527 (by decide +kernel))
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p108553 : Nat.Prime 108553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4523, 1)]) (.cons p2 (.cons p3 (.cons p4523 .nil))) (by decide +kernel)
private theorem p3374912771 : Nat.Prime 3374912771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3109, 1), (108553, 1)]) (.cons p2 (.cons p5 (.cons p3109 (.cons p108553 .nil)))) (by decide +kernel)
private theorem p1550971 : Nat.Prime 1550971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p907 .nil))))) (by decide +kernel)
private theorem p3374912897 : Nat.Prime 3374912897 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (1550971, 1)]) (.cons p2 (.cons p17 (.cons p1550971 .nil))) (by decide +kernel)
private theorem row14522 : Covered 14522 14523 :=
  one (certified_pair (j:=14522) (d:=63) p3374912771 p3374912897 (by decide +kernel))
private theorem p11369 : Nat.Prime 11369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p22739 : Nat.Prime 22739 :=
  certified_prime (a:=2) (f:=[(2, 1), (11369, 1)]) (.cons p2 (.cons p11369 .nil)) (by decide +kernel)
private theorem p56256287 : Nat.Prime 56256287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1237, 1), (22739, 1)]) (.cons p2 (.cons p1237 (.cons p22739 .nil))) (by decide +kernel)
private theorem p3375377221 : Nat.Prime 3375377221 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (56256287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p56256287 .nil)))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3375377983 : Nat.Prime 3375377983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (2237, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2237 (.cons p4931 .nil))))) (by decide +kernel)
private theorem row14523 : Covered 14523 14524 :=
  one (certified_pair (j:=14523) (d:=381) p3375377221 p3375377983 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p3375842231 : Nat.Prime 3375842231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (113, 1), (881, 1), (3391, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p881 (.cons p3391 .nil))))) (by decide +kernel)
private theorem p146191 : Nat.Prime 146191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p443 .nil))))) (by decide +kernel)
private theorem p3375842573 : Nat.Prime 3375842573 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (251, 1), (146191, 1)]) (.cons p2 (.cons p23 (.cons p251 (.cons p146191 .nil)))) (by decide +kernel)
private theorem row14524 : Covered 14524 14525 :=
  one (certified_pair (j:=14524) (d:=171) p3375842231 p3375842573 (by decide +kernel))
private theorem p52081 : Nat.Prime 52081 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p3376307069 : Nat.Prime 3376307069 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (853, 1), (52081, 1)]) (.cons p2 (.cons p19 (.cons p853 (.cons p52081 .nil)))) (by decide +kernel)
private theorem p29033 : Nat.Prime 29033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (191, 1)]) (.cons p2 (.cons p19 (.cons p191 .nil))) (by decide +kernel)
private theorem p1916179 : Nat.Prime 1916179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (29033, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29033 .nil)))) (by decide +kernel)
private theorem p3376307399 : Nat.Prime 3376307399 :=
  certified_prime (a:=11) (f:=[(2, 1), (881, 1), (1916179, 1)]) (.cons p2 (.cons p881 (.cons p1916179 .nil))) (by decide +kernel)
private theorem row14525 : Covered 14525 14526 :=
  one (certified_pair (j:=14525) (d:=165) p3376307069 p3376307399 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p3376771969 : Nat.Prime 3376771969 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (31, 1), (331, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p331 (.cons p857 .nil))))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p365689 : Nat.Prime 365689 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p3376772227 : Nat.Prime 3376772227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (19, 1), (365689, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p365689 .nil)))) (by decide +kernel)
private theorem row14526 : Covered 14526 14527 :=
  one (certified_pair (j:=14526) (d:=129) p3376771969 p3376772227 (by decide +kernel))
private theorem p14537 : Nat.Prime 14537 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (79, 1)]) (.cons p2 (.cons p23 (.cons p79 .nil))) (by decide +kernel)
private theorem p4797211 : Nat.Prime 4797211 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (14537, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p14537 .nil))))) (by decide +kernel)
private theorem p76755377 : Nat.Prime 76755377 :=
  certified_prime (a:=3) (f:=[(2, 4), (4797211, 1)]) (.cons p2 (.cons p4797211 .nil)) (by decide +kernel)
private theorem p3377236589 : Nat.Prime 3377236589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (76755377, 1)]) (.cons p2 (.cons p11 (.cons p76755377 .nil))) (by decide +kernel)
private theorem p797647 : Nat.Prime 797647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3593 .nil)))) (by decide +kernel)
private theorem p3377237399 : Nat.Prime 3377237399 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (73, 1), (797647, 1)]) (.cons p2 (.cons p29 (.cons p73 (.cons p797647 .nil)))) (by decide +kernel)
private theorem row14527 : Covered 14527 14528 :=
  one (certified_pair (j:=14527) (d:=405) p3377236589 p3377237399 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p1045081 : Nat.Prime 1045081 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (5, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2903 .nil)))) (by decide +kernel)
private theorem p3377701793 : Nat.Prime 3377701793 :=
  certified_prime (a:=3) (f:=[(2, 5), (101, 1), (1045081, 1)]) (.cons p2 (.cons p101 (.cons p1045081 .nil))) (by decide +kernel)
private theorem p35933 : Nat.Prime 35933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (691, 1)]) (.cons p2 (.cons p13 (.cons p691 .nil))) (by decide +kernel)
private theorem p67554041 : Nat.Prime 67554041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (47, 1), (35933, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p35933 .nil)))) (by decide +kernel)
private theorem p3377702051 : Nat.Prime 3377702051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (67554041, 1)]) (.cons p2 (.cons p5 (.cons p67554041 .nil))) (by decide +kernel)
private theorem row14528 : Covered 14528 14529 :=
  one (certified_pair (j:=14528) (d:=129) p3377701793 p3377702051 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p80021 : Nat.Prime 80021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4001, 1)]) (.cons p2 (.cons p5 (.cons p4001 .nil))) (by decide +kernel)
private theorem p3378166537 : Nat.Prime 3378166537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1759, 1), (80021, 1)]) (.cons p2 (.cons p3 (.cons p1759 (.cons p80021 .nil)))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p20897 : Nat.Prime 20897 :=
  certified_prime (a:=3) (f:=[(2, 5), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p3378167227 : Nat.Prime 3378167227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (1283, 1), (20897, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1283 (.cons p20897 .nil))))) (by decide +kernel)
private theorem row14529 : Covered 14529 14530 :=
  one (certified_pair (j:=14529) (d:=345) p3378166537 p3378167227 (by decide +kernel))
private theorem p47581 : Nat.Prime 47581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p61 .nil))))) (by decide +kernel)
private theorem p3378631649 : Nat.Prime 3378631649 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (317, 1), (47581, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p47581 .nil)))) (by decide +kernel)
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p156259 : Nat.Prime 156259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (8681, 1)]) (.cons p2 (.cons p3 (.cons p8681 .nil))) (by decide +kernel)
private theorem p3378632099 : Nat.Prime 3378632099 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (569, 1), (156259, 1)]) (.cons p2 (.cons p19 (.cons p569 (.cons p156259 .nil)))) (by decide +kernel)
private theorem row14530 : Covered 14530 14531 :=
  one (certified_pair (j:=14530) (d:=225) p3378631649 p3378632099 (by decide +kernel))
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2488289 : Nat.Prime 2488289 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (7069, 1)]) (.cons p2 (.cons p11 (.cons p7069 .nil))) (by decide +kernel)
private theorem p3379096463 : Nat.Prime 3379096463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (97, 1), (2488289, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p2488289 .nil)))) (by decide +kernel)
private theorem p13903 : Nat.Prime 13903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p3420139 : Nat.Prime 3420139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (13903, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p13903 .nil)))) (by decide +kernel)
private theorem p3379097333 : Nat.Prime 3379097333 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (3420139, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p3420139 .nil)))) (by decide +kernel)
private theorem row14531 : Covered 14531 14532 :=
  one (certified_pair (j:=14531) (d:=435) p3379096463 p3379097333 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p470167 : Nat.Prime 470167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3407 .nil)))) (by decide +kernel)
private theorem p3379560397 : Nat.Prime 3379560397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (599, 1), (470167, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p470167 .nil)))) (by decide +kernel)
private theorem p19237 : Nat.Prime 19237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p461689 : Nat.Prime 461689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19237, 1)]) (.cons p2 (.cons p3 (.cons p19237 .nil))) (by decide +kernel)
private theorem p112652117 : Nat.Prime 112652117 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (461689, 1)]) (.cons p2 (.cons p61 (.cons p461689 .nil))) (by decide +kernel)
private theorem p3379563511 : Nat.Prime 3379563511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (112652117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p112652117 .nil)))) (by decide +kernel)
private theorem row14532 : Covered 14532 14533 :=
  one (certified_pair (j:=14532) (d:=1557) p3379560397 p3379563511 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p662231 : Nat.Prime 662231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (1409, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p422503379 : Nat.Prime 422503379 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (29, 1), (662231, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p662231 .nil)))) (by decide +kernel)
private theorem p3380027033 : Nat.Prime 3380027033 :=
  certified_prime (a:=3) (f:=[(2, 3), (422503379, 1)]) (.cons p2 (.cons p422503379 .nil)) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p482861 : Nat.Prime 482861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (3449, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3449 .nil)))) (by decide +kernel)
private theorem p67600541 : Nat.Prime 67600541 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (482861, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p482861 .nil)))) (by decide +kernel)
private theorem p3380027051 : Nat.Prime 3380027051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (67600541, 1)]) (.cons p2 (.cons p5 (.cons p67600541 .nil))) (by decide +kernel)
private theorem row14533 : Covered 14533 14534 :=
  one (certified_pair (j:=14533) (d:=9) p3380027033 p3380027051 (by decide +kernel))
private theorem p10121233 : Nat.Prime 10121233 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (29, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p661 .nil))))) (by decide +kernel)
private theorem p3380491823 : Nat.Prime 3380491823 :=
  certified_prime (a:=5) (f:=[(2, 1), (167, 1), (10121233, 1)]) (.cons p2 (.cons p167 (.cons p10121233 .nil))) (by decide +kernel)
private theorem p3380492501 : Nat.Prime 3380492501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 4), (7, 1), (11, 1), (17, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p1033 .nil)))))) (by decide +kernel)
private theorem row14534 : Covered 14534 14535 :=
  one (certified_pair (j:=14534) (d:=339) p3380491823 p3380492501 (by decide +kernel))
private theorem p1161841 : Nat.Prime 1161841 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p103 .nil))))) (by decide +kernel)
private theorem p3380957311 : Nat.Prime 3380957311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (1161841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p1161841 .nil))))) (by decide +kernel)
private theorem p3380957317 : Nat.Prime 3380957317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 2), (881, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p881 .nil)))) (by decide +kernel)
private theorem row14535 : Covered 14535 14536 :=
  one (certified_pair (j:=14535) (d:=3) p3380957311 p3380957317 (by decide +kernel))
private theorem p845355487 : Nat.Prime 845355487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (113, 1), (137, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p113 (.cons p137 (.cons p479 .nil)))))) (by decide +kernel)
private theorem p3381421949 : Nat.Prime 3381421949 :=
  certified_prime (a:=2) (f:=[(2, 2), (845355487, 1)]) (.cons p2 (.cons p845355487 .nil)) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5234401 : Nat.Prime 5234401 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 2), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p727 .nil)))) (by decide +kernel)
private theorem p3381423047 : Nat.Prime 3381423047 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (19, 1), (5234401, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p5234401 .nil)))) (by decide +kernel)
private theorem row14536 : Covered 14536 14537 :=
  one (certified_pair (j:=14536) (d:=549) p3381421949 p3381423047 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11198303 : Nat.Prime 11198303 :=
  certified_prime (a:=5) (f:=[(2, 1), (2161, 1), (2591, 1)]) (.cons p2 (.cons p2161 (.cons p2591 .nil))) (by decide +kernel)
private theorem p3381887507 : Nat.Prime 3381887507 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (11198303, 1)]) (.cons p2 (.cons p151 (.cons p11198303 .nil))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p14369 : Nat.Prime 14369 :=
  certified_prime (a:=3) (f:=[(2, 5), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p42273599 : Nat.Prime 42273599 :=
  certified_prime (a:=7) (f:=[(2, 1), (1471, 1), (14369, 1)]) (.cons p2 (.cons p1471 (.cons p14369 .nil))) (by decide +kernel)
private theorem p3381887921 : Nat.Prime 3381887921 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (42273599, 1)]) (.cons p2 (.cons p5 (.cons p42273599 .nil))) (by decide +kernel)
private theorem row14537 : Covered 14537 14538 :=
  one (certified_pair (j:=14537) (d:=207) p3381887507 p3381887921 (by decide +kernel))
private theorem p273919 : Nat.Prime 273919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p643 .nil)))) (by decide +kernel)
private theorem p11504599 : Nat.Prime 11504599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (273919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p273919 .nil)))) (by decide +kernel)
private theorem p3382352107 : Nat.Prime 3382352107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (11504599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11504599 .nil)))) (by decide +kernel)
private theorem p16633 : Nat.Prime 16633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3382353817 : Nat.Prime 3382353817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (229, 1), (16633, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p229 (.cons p16633 .nil))))) (by decide +kernel)
private theorem row14538 : Covered 14538 14539 :=
  one (certified_pair (j:=14538) (d:=855) p3382352107 p3382353817 (by decide +kernel))
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p56531 : Nat.Prime 56531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5653, 1)]) (.cons p2 (.cons p5 (.cons p5653 .nil))) (by decide +kernel)
private theorem p1130621 : Nat.Prime 1130621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (56531, 1)]) (.cons p2 (.cons p5 (.cons p56531 .nil))) (by decide +kernel)
private theorem p76882229 : Nat.Prime 76882229 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1130621, 1)]) (.cons p2 (.cons p17 (.cons p1130621 .nil))) (by decide +kernel)
private theorem p3382818077 : Nat.Prime 3382818077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (76882229, 1)]) (.cons p2 (.cons p11 (.cons p76882229 .nil))) (by decide +kernel)
private theorem p3382818407 : Nat.Prime 3382818407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 2), (19, 1), (41, 1), (683, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p41 (.cons p683 .nil)))))) (by decide +kernel)
private theorem row14539 : Covered 14539 14540 :=
  one (certified_pair (j:=14539) (d:=165) p3382818077 p3382818407 (by decide +kernel))
private theorem p1329907 : Nat.Prime 1329907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 2), (419, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p419 .nil)))) (by decide +kernel)
private theorem p422910427 : Nat.Prime 422910427 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (53, 1), (1329907, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1329907 .nil)))) (by decide +kernel)
private theorem p1691641709 : Nat.Prime 1691641709 :=
  certified_prime (a:=2) (f:=[(2, 2), (422910427, 1)]) (.cons p2 (.cons p422910427 .nil)) (by decide +kernel)
private theorem p3383283419 : Nat.Prime 3383283419 :=
  certified_prime (a:=2) (f:=[(2, 1), (1691641709, 1)]) (.cons p2 (.cons p1691641709 .nil)) (by decide +kernel)
private theorem p14947 : Nat.Prime 14947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9835127 : Nat.Prime 9835127 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (47, 1), (14947, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p14947 .nil)))) (by decide +kernel)
private theorem p3383283689 : Nat.Prime 3383283689 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (9835127, 1)]) (.cons p2 (.cons p43 (.cons p9835127 .nil))) (by decide +kernel)
private theorem row14540 : Covered 14540 14541 :=
  one (certified_pair (j:=14540) (d:=135) p3383283419 p3383283689 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p329993 : Nat.Prime 329993 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p167 .nil)))) (by decide +kernel)
private theorem p3383748223 : Nat.Prime 3383748223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1709, 1), (329993, 1)]) (.cons p2 (.cons p3 (.cons p1709 (.cons p329993 .nil)))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p3383749573 : Nat.Prime 3383749573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (239, 1), (5437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p239 (.cons p5437 .nil)))))) (by decide +kernel)
private theorem row14541 : Covered 14541 14542 :=
  one (certified_pair (j:=14541) (d:=675) p3383748223 p3383749573 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p136769 : Nat.Prime 136769 :=
  certified_prime (a:=3) (f:=[(2, 6), (2137, 1)]) (.cons p2 (.cons p2137 .nil)) (by decide +kernel)
private theorem p1641229 : Nat.Prime 1641229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (136769, 1)]) (.cons p2 (.cons p3 (.cons p136769 .nil))) (by decide +kernel)
private theorem p3384214199 : Nat.Prime 3384214199 :=
  certified_prime (a:=7) (f:=[(2, 1), (1031, 1), (1641229, 1)]) (.cons p2 (.cons p1031 (.cons p1641229 .nil))) (by decide +kernel)
private theorem p14629 : Nat.Prime 14629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p846053587 : Nat.Prime 846053587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (17, 1), (14629, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p14629 .nil))))) (by decide +kernel)
private theorem p3384214349 : Nat.Prime 3384214349 :=
  certified_prime (a:=2) (f:=[(2, 2), (846053587, 1)]) (.cons p2 (.cons p846053587 .nil)) (by decide +kernel)
private theorem row14542 : Covered 14542 14543 :=
  one (certified_pair (j:=14542) (d:=75) p3384214199 p3384214349 (by decide +kernel))
private theorem p11671307 : Nat.Prime 11671307 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (317, 1), (449, 1)]) (.cons p2 (.cons p41 (.cons p317 (.cons p449 .nil)))) (by decide +kernel)
private theorem p3384679031 : Nat.Prime 3384679031 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (29, 1), (11671307, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p11671307 .nil)))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p3384680333 : Nat.Prime 3384680333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (73, 1), (593, 1), (1777, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p593 (.cons p1777 .nil))))) (by decide +kernel)
private theorem row14543 : Covered 14543 14544 :=
  one (certified_pair (j:=14543) (d:=651) p3384679031 p3384680333 (by decide +kernel))
private theorem p8609 : Nat.Prime 8609 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p3385144891 : Nat.Prime 3385144891 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (257, 1), (8609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p257 (.cons p8609 .nil)))))) (by decide +kernel)
private theorem p632501 : Nat.Prime 632501 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3385145353 : Nat.Prime 3385145353 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (223, 1), (632501, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p632501 .nil)))) (by decide +kernel)
private theorem row14544 : Covered 14544 14545 :=
  one (certified_pair (j:=14544) (d:=231) p3385144891 p3385145353 (by decide +kernel))
private theorem p5837257 : Nat.Prime 5837257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p251 .nil))))) (by decide +kernel)
private theorem p3385609061 : Nat.Prime 3385609061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (5837257, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p5837257 .nil)))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p55411 : Nat.Prime 55411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1847 .nil)))) (by decide +kernel)
private theorem p130215851 : Nat.Prime 130215851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (47, 1), (55411, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p55411 .nil)))) (by decide +kernel)
private theorem p3385612127 : Nat.Prime 3385612127 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (130215851, 1)]) (.cons p2 (.cons p13 (.cons p130215851 .nil))) (by decide +kernel)
private theorem row14545 : Covered 14545 14546 :=
  one (certified_pair (j:=14545) (d:=1533) p3385609061 p3385612127 (by decide +kernel))
private theorem p3386075969 : Nat.Prime 3386075969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (83, 1), (167, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p167 (.cons p347 .nil))))) (by decide +kernel)
private theorem p14561 : Nat.Prime 14561 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1252247 : Nat.Prime 1252247 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (14561, 1)]) (.cons p2 (.cons p43 (.cons p14561 .nil))) (by decide +kernel)
private theorem p10017977 : Nat.Prime 10017977 :=
  certified_prime (a:=3) (f:=[(2, 3), (1252247, 1)]) (.cons p2 (.cons p1252247 .nil)) (by decide +kernel)
private theorem p3386076227 : Nat.Prime 3386076227 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (10017977, 1)]) (.cons p2 (.cons p13 (.cons p10017977 .nil))) (by decide +kernel)
private theorem row14546 : Covered 14546 14547 :=
  one (certified_pair (j:=14546) (d:=129) p3386075969 p3386076227 (by decide +kernel))
private theorem p17638237 : Nat.Prime 17638237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 2), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p101 .nil))))) (by decide +kernel)
private theorem p282211793 : Nat.Prime 282211793 :=
  certified_prime (a:=3) (f:=[(2, 4), (17638237, 1)]) (.cons p2 (.cons p17638237 .nil)) (by decide +kernel)
private theorem p3386541517 : Nat.Prime 3386541517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (282211793, 1)]) (.cons p2 (.cons p3 (.cons p282211793 .nil))) (by decide +kernel)
private theorem p16069 : Nat.Prime 16069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p3386541751 : Nat.Prime 3386541751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (281, 1), (16069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 (.cons p16069 .nil))))) (by decide +kernel)
private theorem row14547 : Covered 14547 14548 :=
  one (certified_pair (j:=14547) (d:=117) p3386541517 p3386541751 (by decide +kernel))
private theorem p644653 : Nat.Prime 644653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p127 .nil)))) (by decide +kernel)
private theorem p3387006863 : Nat.Prime 3387006863 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (71, 1), (644653, 1)]) (.cons p2 (.cons p37 (.cons p71 (.cons p644653 .nil)))) (by decide +kernel)
private theorem p590071 : Nat.Prime 590071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p3387007541 : Nat.Prime 3387007541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (41, 1), (590071, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p590071 .nil))))) (by decide +kernel)
private theorem row14548 : Covered 14548 14549 :=
  one (certified_pair (j:=14548) (d:=339) p3387006863 p3387007541 (by decide +kernel))
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p356351 : Nat.Prime 356351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7127, 1)]) (.cons p2 (.cons p5 (.cons p7127 .nil))) (by decide +kernel)
private theorem p3387472607 : Nat.Prime 3387472607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (97, 1), (356351, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p356351 .nil)))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3387472997 : Nat.Prime 3387472997 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (1699, 1), (3301, 1)]) (.cons p2 (.cons p151 (.cons p1699 (.cons p3301 .nil)))) (by decide +kernel)
private theorem row14549 : Covered 14549 14550 :=
  one (certified_pair (j:=14549) (d:=195) p3387472607 p3387472997 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5377679 : Nat.Prime 5377679 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (277, 1), (571, 1)]) (.cons p2 (.cons p17 (.cons p277 (.cons p571 .nil)))) (by decide +kernel)
private theorem p3387937771 : Nat.Prime 3387937771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (5377679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5377679 .nil))))) (by decide +kernel)
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p33317 : Nat.Prime 33317 :=
  certified_prime (a:=2) (f:=[(2, 2), (8329, 1)]) (.cons p2 (.cons p8329 .nil)) (by decide +kernel)
private theorem p3387939097 : Nat.Prime 3387939097 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (19, 1), (223, 1), (33317, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p223 (.cons p33317 .nil))))) (by decide +kernel)
private theorem row14550 : Covered 14550 14551 :=
  one (certified_pair (j:=14550) (d:=663) p3387937771 p3387939097 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14605187 : Nat.Prime 14605187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (197, 1), (1951, 1)]) (.cons p2 (.cons p19 (.cons p197 (.cons p1951 .nil)))) (by decide +kernel)
private theorem p1694201693 : Nat.Prime 1694201693 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (14605187, 1)]) (.cons p2 (.cons p29 (.cons p14605187 .nil))) (by decide +kernel)
private theorem p3388403387 : Nat.Prime 3388403387 :=
  certified_prime (a:=2) (f:=[(2, 1), (1694201693, 1)]) (.cons p2 (.cons p1694201693 .nil)) (by decide +kernel)
private theorem p423550601 : Nat.Prime 423550601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (79, 1), (2437, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p2437 .nil))))) (by decide +kernel)
private theorem p3388404809 : Nat.Prime 3388404809 :=
  certified_prime (a:=3) (f:=[(2, 3), (423550601, 1)]) (.cons p2 (.cons p423550601 .nil)) (by decide +kernel)
private theorem row14551 : Covered 14551 14552 :=
  one (certified_pair (j:=14551) (d:=711) p3388403387 p3388404809 (by decide +kernel))
private theorem p847217407 : Nat.Prime 847217407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (1051, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1051 (.cons p1129 .nil)))))) (by decide +kernel)
private theorem p3388869629 : Nat.Prime 3388869629 :=
  certified_prime (a:=2) (f:=[(2, 2), (847217407, 1)]) (.cons p2 (.cons p847217407 .nil)) (by decide +kernel)
private theorem p1662841 : Nat.Prime 1662841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p149 .nil))))) (by decide +kernel)
private theorem p3388869959 : Nat.Prime 3388869959 :=
  certified_prime (a:=13) (f:=[(2, 1), (1019, 1), (1662841, 1)]) (.cons p2 (.cons p1019 (.cons p1662841 .nil))) (by decide +kernel)
private theorem row14552 : Covered 14552 14553 :=
  one (certified_pair (j:=14552) (d:=165) p3388869629 p3388869959 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p79843 : Nat.Prime 79843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p3389335351 : Nat.Prime 3389335351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (283, 1), (79843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 (.cons p79843 .nil))))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p282444641 : Nat.Prime 282444641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (43, 1), (61, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p61 (.cons p673 .nil))))) (by decide +kernel)
private theorem p3389335693 : Nat.Prime 3389335693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (282444641, 1)]) (.cons p2 (.cons p3 (.cons p282444641 .nil))) (by decide +kernel)
private theorem row14553 : Covered 14553 14554 :=
  one (certified_pair (j:=14553) (d:=171) p3389335351 p3389335693 (by decide +kernel))
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p139901 : Nat.Prime 139901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1399, 1)]) (.cons p2 (.cons p5 (.cons p1399 .nil))) (by decide +kernel)
private theorem p3389801231 : Nat.Prime 3389801231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2423, 1), (139901, 1)]) (.cons p2 (.cons p5 (.cons p2423 (.cons p139901 .nil)))) (by decide +kernel)
private theorem p173729 : Nat.Prime 173729 :=
  certified_prime (a:=3) (f:=[(2, 5), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p3127123 : Nat.Prime 3127123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (173729, 1)]) (.cons p2 (.cons p3 (.cons p173729 .nil))) (by decide +kernel)
private theorem p3389801333 : Nat.Prime 3389801333 :=
  certified_prime (a:=2) (f:=[(2, 2), (271, 1), (3127123, 1)]) (.cons p2 (.cons p271 (.cons p3127123 .nil))) (by decide +kernel)
private theorem row14554 : Covered 14554 14555 :=
  one (certified_pair (j:=14554) (d:=51) p3389801231 p3389801333 (by decide +kernel))
private theorem p3390266951 : Nat.Prime 3390266951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (31, 1), (193, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p193 (.cons p1619 .nil)))))) (by decide +kernel)
private theorem p10687 : Nat.Prime 10687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p384733 : Nat.Prime 384733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (10687, 1)]) (.cons p2 (.cons p3 (.cons p10687 .nil))) (by decide +kernel)
private theorem p3390267197 : Nat.Prime 3390267197 :=
  certified_prime (a:=2) (f:=[(2, 2), (2203, 1), (384733, 1)]) (.cons p2 (.cons p2203 (.cons p384733 .nil))) (by decide +kernel)
private theorem row14555 : Covered 14555 14556 :=
  one (certified_pair (j:=14555) (d:=123) p3390266951 p3390267197 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p3390732643 : Nat.Prime 3390732643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (4349, 1), (11813, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4349 (.cons p11813 .nil))))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p49261 : Nat.Prime 49261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p821 .nil)))) (by decide +kernel)
private theorem p3390733153 : Nat.Prime 3390733153 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (239, 1), (49261, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p49261 .nil)))) (by decide +kernel)
private theorem row14556 : Covered 14556 14557 :=
  one (certified_pair (j:=14556) (d:=255) p3390732643 p3390733153 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p17231 : Nat.Prime 17231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p1723 .nil))) (by decide +kernel)
private theorem p3391198649 : Nat.Prime 3391198649 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (337, 1), (17231, 1)]) (.cons p2 (.cons p73 (.cons p337 (.cons p17231 .nil)))) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p735937 : Nat.Prime 735937 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (3833, 1)]) (.cons p2 (.cons p3 (.cons p3833 .nil))) (by decide +kernel)
private theorem p2943749 : Nat.Prime 2943749 :=
  certified_prime (a:=2) (f:=[(2, 2), (735937, 1)]) (.cons p2 (.cons p735937 .nil)) (by decide +kernel)
private theorem p423899857 : Nat.Prime 423899857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (2943749, 1)]) (.cons p2 (.cons p3 (.cons p2943749 .nil))) (by decide +kernel)
private theorem p1695599429 : Nat.Prime 1695599429 :=
  certified_prime (a:=2) (f:=[(2, 2), (423899857, 1)]) (.cons p2 (.cons p423899857 .nil)) (by decide +kernel)
private theorem p3391198859 : Nat.Prime 3391198859 :=
  certified_prime (a:=2) (f:=[(2, 1), (1695599429, 1)]) (.cons p2 (.cons p1695599429 .nil)) (by decide +kernel)
private theorem row14557 : Covered 14557 14558 :=
  one (certified_pair (j:=14557) (d:=105) p3391198649 p3391198859 (by decide +kernel))
private theorem p35027 : Nat.Prime 35027 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (211, 1)]) (.cons p2 (.cons p83 (.cons p211 .nil))) (by decide +kernel)
private theorem p3391664411 : Nat.Prime 3391664411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (421, 1), (35027, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p421 (.cons p35027 .nil))))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p423958109 : Nat.Prime 423958109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (293, 1), (1667, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p293 (.cons p1667 .nil))))) (by decide +kernel)
private theorem p3391664873 : Nat.Prime 3391664873 :=
  certified_prime (a:=3) (f:=[(2, 3), (423958109, 1)]) (.cons p2 (.cons p423958109 .nil)) (by decide +kernel)
private theorem row14558 : Covered 14558 14559 :=
  one (certified_pair (j:=14558) (d:=231) p3391664411 p3391664873 (by decide +kernel))
private theorem p3392130073 : Nat.Prime 3392130073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2339, 1), (60427, 1)]) (.cons p2 (.cons p3 (.cons p2339 (.cons p60427 .nil)))) (by decide +kernel)
private theorem p3392131051 : Nat.Prime 3392131051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (223, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p223 (.cons p439 .nil))))))) (by decide +kernel)
private theorem row14559 : Covered 14559 14560 :=
  one (certified_pair (j:=14559) (d:=489) p3392130073 p3392131051 (by decide +kernel))
private theorem p239929 : Nat.Prime 239929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p769 .nil)))) (by decide +kernel)
private theorem p3392596061 : Nat.Prime 3392596061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (101, 1), (239929, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p239929 .nil))))) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p3392596967 : Nat.Prime 3392596967 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (113, 1), (233, 1), (5857, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p233 (.cons p5857 .nil))))) (by decide +kernel)
private theorem row14560 : Covered 14560 14561 :=
  one (certified_pair (j:=14560) (d:=453) p3392596061 p3392596967 (by decide +kernel))
private theorem p17431 : Nat.Prime 17431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 .nil))))) (by decide +kernel)
private theorem p383483 : Nat.Prime 383483 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17431, 1)]) (.cons p2 (.cons p11 (.cons p17431 .nil))) (by decide +kernel)
private theorem p766967 : Nat.Prime 766967 :=
  certified_prime (a:=5) (f:=[(2, 1), (383483, 1)]) (.cons p2 (.cons p383483 .nil)) (by decide +kernel)
private theorem p10737539 : Nat.Prime 10737539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (766967, 1)]) (.cons p2 (.cons p7 (.cons p766967 .nil))) (by decide +kernel)
private theorem p21475079 : Nat.Prime 21475079 :=
  certified_prime (a:=13) (f:=[(2, 1), (10737539, 1)]) (.cons p2 (.cons p10737539 .nil)) (by decide +kernel)
private theorem p3393062483 : Nat.Prime 3393062483 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (21475079, 1)]) (.cons p2 (.cons p79 (.cons p21475079 .nil))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p3393062513 : Nat.Prime 3393062513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (4831, 1), (6271, 1)]) (.cons p2 (.cons p7 (.cons p4831 (.cons p6271 .nil)))) (by decide +kernel)
private theorem row14561 : Covered 14561 14562 :=
  one (certified_pair (j:=14561) (d:=15) p3393062483 p3393062513 (by decide +kernel))
private theorem p89591 : Nat.Prime 89591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3393527899 : Nat.Prime 3393527899 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (59, 1), (107, 1), (89591, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p107 (.cons p89591 .nil))))) (by decide +kernel)
private theorem p1428253 : Nat.Prime 1428253 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 3), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p347 .nil)))) (by decide +kernel)
private theorem p3393529129 : Nat.Prime 3393529129 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 3), (11, 1), (1428253, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1428253 .nil)))) (by decide +kernel)
private theorem row14562 : Covered 14562 14563 :=
  one (certified_pair (j:=14562) (d:=615) p3393527899 p3393529129 (by decide +kernel))
private theorem p3393994451 : Nat.Prime 3393994451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (811, 1), (1087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p811 (.cons p1087 .nil)))))) (by decide +kernel)
private theorem p96289 : Nat.Prime 96289 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3393994673 : Nat.Prime 3393994673 :=
  certified_prime (a:=3) (f:=[(2, 4), (2203, 1), (96289, 1)]) (.cons p2 (.cons p2203 (.cons p96289 .nil))) (by decide +kernel)
private theorem row14563 : Covered 14563 14564 :=
  one (certified_pair (j:=14563) (d:=111) p3393994451 p3393994673 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p3394460117 : Nat.Prime 3394460117 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (1753, 1), (4793, 1)]) (.cons p2 (.cons p101 (.cons p1753 (.cons p4793 .nil)))) (by decide +kernel)
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p65419 : Nat.Prime 65419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10903, 1)]) (.cons p2 (.cons p3 (.cons p10903 .nil))) (by decide +kernel)
private theorem p36111289 : Nat.Prime 36111289 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (23, 1), (65419, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p65419 .nil)))) (by decide +kernel)
private theorem p3394461167 : Nat.Prime 3394461167 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (36111289, 1)]) (.cons p2 (.cons p47 (.cons p36111289 .nil))) (by decide +kernel)
private theorem row14564 : Covered 14564 14565 :=
  one (certified_pair (j:=14564) (d:=525) p3394460117 p3394461167 (by decide +kernel))
private theorem p6733 : Nat.Prime 6733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3394926727 : Nat.Prime 3394926727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (4423, 1), (6733, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4423 (.cons p6733 .nil))))) (by decide +kernel)
private theorem p1154737 : Nat.Prime 1154737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 8), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3394926781 : Nat.Prime 3394926781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (1154737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1154737 .nil))))) (by decide +kernel)
private theorem row14565 : Covered 14565 14566 :=
  one (certified_pair (j:=14565) (d:=27) p3394926727 p3394926781 (by decide +kernel))
private theorem p29129 : Nat.Prime 29129 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p331 .nil))) (by decide +kernel)
private theorem p3395392757 : Nat.Prime 3395392757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (181, 1), (29129, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p181 (.cons p29129 .nil))))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3395393039 : Nat.Prime 3395393039 :=
  certified_prime (a:=11) (f:=[(2, 1), (113, 1), (3181, 1), (4723, 1)]) (.cons p2 (.cons p113 (.cons p3181 (.cons p4723 .nil)))) (by decide +kernel)
private theorem row14566 : Covered 14566 14567 :=
  one (certified_pair (j:=14566) (d:=141) p3395392757 p3395393039 (by decide +kernel))
private theorem p3395858441 : Nat.Prime 3395858441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (2393, 1), (2729, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2393 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p59443 : Nat.Prime 59443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9907, 1)]) (.cons p2 (.cons p3 (.cons p9907 .nil))) (by decide +kernel)
private theorem p1697929853 : Nat.Prime 1697929853 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (193, 1), (59443, 1)]) (.cons p2 (.cons p37 (.cons p193 (.cons p59443 .nil)))) (by decide +kernel)
private theorem p3395859707 : Nat.Prime 3395859707 :=
  certified_prime (a:=2) (f:=[(2, 1), (1697929853, 1)]) (.cons p2 (.cons p1697929853 .nil)) (by decide +kernel)
private theorem row14567 : Covered 14567 14568 :=
  one (certified_pair (j:=14567) (d:=633) p3395858441 p3395859707 (by decide +kernel))
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3396324871 : Nat.Prime 3396324871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (2551, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2551 (.cons p4931 .nil))))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3396325693 : Nat.Prime 3396325693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (2273, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2273 (.cons p3037 .nil))))) (by decide +kernel)
private theorem row14568 : Covered 14568 14569 :=
  one (certified_pair (j:=14568) (d:=411) p3396324871 p3396325693 (by decide +kernel))
private theorem p76781 : Nat.Prime 76781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p349 .nil)))) (by decide +kernel)
private theorem p3396791441 : Nat.Prime 3396791441 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (79, 1), (76781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p76781 .nil))))) (by decide +kernel)
private theorem p4235401 : Nat.Prime 4235401 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 2), (5, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p181 .nil))))) (by decide +kernel)
private theorem p3396791603 : Nat.Prime 3396791603 :=
  certified_prime (a:=2) (f:=[(2, 1), (401, 1), (4235401, 1)]) (.cons p2 (.cons p401 (.cons p4235401 .nil))) (by decide +kernel)
private theorem row14569 : Covered 14569 14570 :=
  one (certified_pair (j:=14569) (d:=81) p3396791441 p3396791603 (by decide +kernel))
private theorem p60665317 : Nat.Prime 60665317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (347, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p347 (.cons p857 .nil))))) (by decide +kernel)
private theorem p242661269 : Nat.Prime 242661269 :=
  certified_prime (a:=2) (f:=[(2, 2), (60665317, 1)]) (.cons p2 (.cons p60665317 .nil)) (by decide +kernel)
private theorem p3397257767 : Nat.Prime 3397257767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (242661269, 1)]) (.cons p2 (.cons p7 (.cons p242661269 .nil))) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p69247 : Nat.Prime 69247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3847, 1)]) (.cons p2 (.cons p3 (.cons p3847 .nil))) (by decide +kernel)
private theorem p3397257821 : Nat.Prime 3397257821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (223, 1), (69247, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p223 (.cons p69247 .nil))))) (by decide +kernel)
private theorem row14570 : Covered 14570 14571 :=
  one (certified_pair (j:=14570) (d:=27) p3397257767 p3397257821 (by decide +kernel))
private theorem p788701 : Nat.Prime 788701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p239 .nil))))) (by decide +kernel)
private theorem p3397723909 : Nat.Prime 3397723909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (359, 1), (788701, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p788701 .nil)))) (by decide +kernel)
private theorem p246319 : Nat.Prime 246319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p673 .nil)))) (by decide +kernel)
private theorem p3397724287 : Nat.Prime 3397724287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (19, 1), (246319, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p246319 .nil))))) (by decide +kernel)
private theorem row14571 : Covered 14571 14572 :=
  one (certified_pair (j:=14571) (d:=189) p3397723909 p3397724287 (by decide +kernel))
private theorem p32674907 : Nat.Prime 32674907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (863, 1), (1721, 1)]) (.cons p2 (.cons p11 (.cons p863 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p3398190329 : Nat.Prime 3398190329 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (32674907, 1)]) (.cons p2 (.cons p13 (.cons p32674907 .nil))) (by decide +kernel)
private theorem p31277 : Nat.Prime 31277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p1117 .nil))) (by decide +kernel)
private theorem p562987 : Nat.Prime 562987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31277, 1)]) (.cons p2 (.cons p3 (.cons p31277 .nil))) (by decide +kernel)
private theorem p3377923 : Nat.Prime 3377923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (562987, 1)]) (.cons p2 (.cons p3 (.cons p562987 .nil))) (by decide +kernel)
private theorem p3398190539 : Nat.Prime 3398190539 :=
  certified_prime (a:=2) (f:=[(2, 1), (503, 1), (3377923, 1)]) (.cons p2 (.cons p503 (.cons p3377923 .nil))) (by decide +kernel)
private theorem row14572 : Covered 14572 14573 :=
  one (certified_pair (j:=14572) (d:=105) p3398190329 p3398190539 (by decide +kernel))
private theorem p16901 : Nat.Prime 16901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p50273 : Nat.Prime 50273 :=
  certified_prime (a:=3) (f:=[(2, 5), (1571, 1)]) (.cons p2 (.cons p1571 .nil)) (by decide +kernel)
private theorem p3398655893 : Nat.Prime 3398655893 :=
  certified_prime (a:=2) (f:=[(2, 2), (16901, 1), (50273, 1)]) (.cons p2 (.cons p16901 (.cons p50273 .nil))) (by decide +kernel)
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p48552253 : Nat.Prime 48552253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (137, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p4219 .nil))))) (by decide +kernel)
private theorem p3398657711 : Nat.Prime 3398657711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (48552253, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p48552253 .nil)))) (by decide +kernel)
private theorem row14573 : Covered 14573 14574 :=
  one (certified_pair (j:=14573) (d:=909) p3398655893 p3398657711 (by decide +kernel))
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p3399123181 : Nat.Prime 3399123181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (1051, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1051 (.cons p2837 .nil)))))) (by decide +kernel)
private theorem p290971 : Nat.Prime 290971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p61 .nil))))) (by decide +kernel)
private theorem p3399123223 : Nat.Prime 3399123223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (59, 1), (290971, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p290971 .nil))))) (by decide +kernel)
private theorem row14574 : Covered 14574 14575 :=
  one (certified_pair (j:=14574) (d:=21) p3399123181 p3399123223 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p4673 : Nat.Prime 4673 :=
  certified_prime (a:=3) (f:=[(2, 6), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p3399588809 : Nat.Prime 3399588809 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (11, 1), (1181, 1), (4673, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1181 (.cons p4673 .nil))))) (by decide +kernel)
private theorem p277427 : Nat.Prime 277427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (37, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p163 .nil)))) (by decide +kernel)
private theorem p3399590459 : Nat.Prime 3399590459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (557, 1), (277427, 1)]) (.cons p2 (.cons p11 (.cons p557 (.cons p277427 .nil)))) (by decide +kernel)
private theorem row14575 : Covered 14575 14576 :=
  one (certified_pair (j:=14575) (d:=825) p3399588809 p3399590459 (by decide +kernel))
private theorem p322097 : Nat.Prime 322097 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (491, 1)]) (.cons p2 (.cons p41 (.cons p491 .nil))) (by decide +kernel)
private theorem p3400055933 : Nat.Prime 3400055933 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (29, 1), (322097, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p322097 .nil))))) (by decide +kernel)
private theorem p19483 : Nat.Prime 19483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p191 .nil)))) (by decide +kernel)
private theorem p87257 : Nat.Prime 87257 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (839, 1)]) (.cons p2 (.cons p13 (.cons p839 .nil))) (by decide +kernel)
private theorem p3400056263 : Nat.Prime 3400056263 :=
  certified_prime (a:=5) (f:=[(2, 1), (19483, 1), (87257, 1)]) (.cons p2 (.cons p19483 (.cons p87257 .nil))) (by decide +kernel)
private theorem row14576 : Covered 14576 14577 :=
  one (certified_pair (j:=14576) (d:=165) p3400055933 p3400056263 (by decide +kernel))
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p566753743 : Nat.Prime 566753743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (41, 1), (79, 1), (9721, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p79 (.cons p9721 .nil))))) (by decide +kernel)
private theorem p3400522459 : Nat.Prime 3400522459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (566753743, 1)]) (.cons p2 (.cons p3 (.cons p566753743 .nil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p187171 : Nat.Prime 187171 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p367 .nil))))) (by decide +kernel)
private theorem p3400522729 : Nat.Prime 3400522729 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (757, 1), (187171, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p187171 .nil)))) (by decide +kernel)
private theorem row14577 : Covered 14577 14578 :=
  one (certified_pair (j:=14577) (d:=135) p3400522459 p3400522729 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p894997 : Nat.Prime 894997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (8287, 1)]) (.cons p2 (.cons p3 (.cons p8287 .nil))) (by decide +kernel)
private theorem p68019773 : Nat.Prime 68019773 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (894997, 1)]) (.cons p2 (.cons p19 (.cons p894997 .nil))) (by decide +kernel)
private theorem p3400988651 : Nat.Prime 3400988651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (68019773, 1)]) (.cons p2 (.cons p5 (.cons p68019773 .nil))) (by decide +kernel)
private theorem p38609 : Nat.Prime 38609 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (127, 1)]) (.cons p2 (.cons p19 (.cons p127 .nil))) (by decide +kernel)
private theorem p3400989593 : Nat.Prime 3400989593 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (13, 1), (38609, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p38609 .nil))))) (by decide +kernel)
private theorem row14578 : Covered 14578 14579 :=
  one (certified_pair (j:=14578) (d:=471) p3400988651 p3400989593 (by decide +kernel))
private theorem p850363453 : Nat.Prime 850363453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (37, 1), (41, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p41 (.cons p677 .nil)))))) (by decide +kernel)
private theorem p3401453813 : Nat.Prime 3401453813 :=
  certified_prime (a:=2) (f:=[(2, 2), (850363453, 1)]) (.cons p2 (.cons p850363453 .nil)) (by decide +kernel)
private theorem p214603 : Nat.Prime 214603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p761 .nil)))) (by decide +kernel)
private theorem p3401457551 : Nat.Prime 3401457551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (317, 1), (214603, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p214603 .nil)))) (by decide +kernel)
private theorem row14579 : Covered 14579 14580 :=
  one (certified_pair (j:=14579) (d:=1869) p3401453813 p3401457551 (by decide +kernel))
private theorem p225263 : Nat.Prime 225263 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3401921827 : Nat.Prime 3401921827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (839, 1), (225263, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p225263 .nil)))) (by decide +kernel)
private theorem p34913 : Nat.Prime 34913 :=
  certified_prime (a:=3) (f:=[(2, 5), (1091, 1)]) (.cons p2 (.cons p1091 .nil)) (by decide +kernel)
private theorem p3401922721 : Nat.Prime 3401922721 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (29, 1), (34913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p34913 .nil)))))) (by decide +kernel)
private theorem row14580 : Covered 14580 14581 :=
  one (certified_pair (j:=14580) (d:=447) p3401921827 p3401922721 (by decide +kernel))
private theorem p3402387587 : Nat.Prime 3402387587 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (89, 1), (1051, 1), (1399, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p1051 (.cons p1399 .nil))))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p3402390209 : Nat.Prime 3402390209 :=
  certified_prime (a:=6) (f:=[(2, 6), (7, 1), (2383, 1), (3187, 1)]) (.cons p2 (.cons p7 (.cons p2383 (.cons p3187 .nil)))) (by decide +kernel)
private theorem row14581 : Covered 14581 14582 :=
  one (certified_pair (j:=14581) (d:=1311) p3402387587 p3402390209 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3402855107 : Nat.Prime 3402855107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (41, 1), (113, 1), (2281, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p41 (.cons p113 (.cons p2281 .nil)))))) (by decide +kernel)
private theorem p3402856001 : Nat.Prime 3402856001 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 3), (17, 1), (131, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p131 (.cons p191 .nil))))) (by decide +kernel)
private theorem row14582 : Covered 14582 14583 :=
  one (certified_pair (j:=14582) (d:=447) p3402855107 p3402856001 (by decide +kernel))
private theorem p13697 : Nat.Prime 13697 :=
  certified_prime (a:=3) (f:=[(2, 7), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p2794189 : Nat.Prime 2794189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (13697, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p13697 .nil)))) (by decide +kernel)
private theorem p3403322203 : Nat.Prime 3403322203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (2794189, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p2794189 .nil))))) (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p3403322281 : Nat.Prime 3403322281 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (1901, 1), (4973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1901 (.cons p4973 .nil))))) (by decide +kernel)
private theorem row14583 : Covered 14583 14584 :=
  one (certified_pair (j:=14583) (d:=39) p3403322203 p3403322281 (by decide +kernel))
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p31481 : Nat.Prime 31481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p787 .nil))) (by decide +kernel)
private theorem p3403788683 : Nat.Prime 3403788683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7723, 1), (31481, 1)]) (.cons p2 (.cons p7 (.cons p7723 (.cons p31481 .nil)))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p69239 : Nat.Prime 69239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (2663, 1)]) (.cons p2 (.cons p13 (.cons p2663 .nil))) (by decide +kernel)
private theorem p3403789241 : Nat.Prime 3403789241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (1229, 1), (69239, 1)]) (.cons p2 (.cons p5 (.cons p1229 (.cons p69239 .nil)))) (by decide +kernel)
private theorem row14584 : Covered 14584 14585 :=
  one (certified_pair (j:=14584) (d:=279) p3403788683 p3403789241 (by decide +kernel))
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p480827 : Nat.Prime 480827 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (5591, 1)]) (.cons p2 (.cons p43 (.cons p5591 .nil))) (by decide +kernel)
private theorem p340425517 : Nat.Prime 340425517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (480827, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p480827 .nil)))) (by decide +kernel)
private theorem p3404255171 : Nat.Prime 3404255171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (340425517, 1)]) (.cons p2 (.cons p5 (.cons p340425517 .nil))) (by decide +kernel)
private theorem p3404256257 : Nat.Prime 3404256257 :=
  certified_prime (a:=3) (f:=[(2, 10), (17, 1), (167, 1), (1171, 1)]) (.cons p2 (.cons p17 (.cons p167 (.cons p1171 .nil)))) (by decide +kernel)
private theorem row14585 : Covered 14585 14586 :=
  one (certified_pair (j:=14585) (d:=543) p3404255171 p3404256257 (by decide +kernel))
private theorem p3404721409 : Nat.Prime 3404721409 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (11, 1), (467, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p467 (.cons p863 .nil))))) (by decide +kernel)
private theorem p3034513 : Nat.Prime 3034513 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p3404723587 : Nat.Prime 3404723587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (3034513, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p3034513 .nil))))) (by decide +kernel)
private theorem row14586 : Covered 14586 14587 :=
  one (certified_pair (j:=14586) (d:=1089) p3404721409 p3404723587 (by decide +kernel))
private theorem p3405189257 : Nat.Prime 3405189257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (191, 1), (241, 1), (1321, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p241 (.cons p1321 .nil))))) (by decide +kernel)
private theorem p30559 : Nat.Prime 30559 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p463 .nil)))) (by decide +kernel)
private theorem p3405189371 : Nat.Prime 3405189371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (1013, 1), (30559, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1013 (.cons p30559 .nil))))) (by decide +kernel)
private theorem row14587 : Covered 14587 14588 :=
  one (certified_pair (j:=14587) (d:=57) p3405189257 p3405189371 (by decide +kernel))
private theorem p6829 : Nat.Prime 6829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p969719 : Nat.Prime 969719 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (6829, 1)]) (.cons p2 (.cons p71 (.cons p6829 .nil))) (by decide +kernel)
private theorem p1939439 : Nat.Prime 1939439 :=
  certified_prime (a:=13) (f:=[(2, 1), (969719, 1)]) (.cons p2 (.cons p969719 .nil)) (by decide +kernel)
private theorem p3878879 : Nat.Prime 3878879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1939439, 1)]) (.cons p2 (.cons p1939439 .nil)) (by decide +kernel)
private theorem p3405655763 : Nat.Prime 3405655763 :=
  certified_prime (a:=2) (f:=[(2, 1), (439, 1), (3878879, 1)]) (.cons p2 (.cons p439 (.cons p3878879 .nil))) (by decide +kernel)
private theorem p3405656561 : Nat.Prime 3405656561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (157, 1), (397, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p397 (.cons p683 .nil))))) (by decide +kernel)
private theorem row14588 : Covered 14588 14589 :=
  one (certified_pair (j:=14588) (d:=399) p3405655763 p3405656561 (by decide +kernel))
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p3406122631 : Nat.Prime 3406122631 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (1069, 1), (11801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1069 (.cons p11801 .nil))))) (by decide +kernel)
private theorem p16111 : Nat.Prime 16111 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p12341027 : Nat.Prime 12341027 :=
  certified_prime (a:=2) (f:=[(2, 1), (383, 1), (16111, 1)]) (.cons p2 (.cons p383 (.cons p16111 .nil))) (by decide +kernel)
private theorem p3406123453 : Nat.Prime 3406123453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (12341027, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p12341027 .nil)))) (by decide +kernel)
private theorem row14589 : Covered 14589 14590 :=
  one (certified_pair (j:=14589) (d:=411) p3406122631 p3406123453 (by decide +kernel))
private theorem p38977 : Nat.Prime 38977 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3406589801 : Nat.Prime 3406589801 :=
  certified_prime (a:=12) (f:=[(2, 3), (5, 2), (19, 1), (23, 1), (38977, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p38977 .nil))))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p14591 : Nat.Prime 14591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p1459 .nil))) (by decide +kernel)
private theorem p22411777 : Nat.Prime 22411777 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (14591, 1)]) (.cons p2 (.cons p3 (.cons p14591 .nil))) (by decide +kernel)
private theorem p1703295053 : Nat.Prime 1703295053 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (22411777, 1)]) (.cons p2 (.cons p19 (.cons p22411777 .nil))) (by decide +kernel)
private theorem p3406590107 : Nat.Prime 3406590107 :=
  certified_prime (a:=2) (f:=[(2, 1), (1703295053, 1)]) (.cons p2 (.cons p1703295053 .nil)) (by decide +kernel)
private theorem row14590 : Covered 14590 14591 :=
  one (certified_pair (j:=14590) (d:=153) p3406589801 p3406590107 (by decide +kernel))
private theorem p12373 : Nat.Prime 12373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p1031 .nil))) (by decide +kernel)
private theorem p123731 : Nat.Prime 123731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12373, 1)]) (.cons p2 (.cons p5 (.cons p12373 .nil))) (by decide +kernel)
private theorem p3407056817 : Nat.Prime 3407056817 :=
  certified_prime (a:=3) (f:=[(2, 4), (1721, 1), (123731, 1)]) (.cons p2 (.cons p1721 (.cons p123731 .nil))) (by decide +kernel)
private theorem p3407056979 : Nat.Prime 3407056979 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (47, 1), (71, 1), (107, 1), (367, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p71 (.cons p107 (.cons p367 .nil)))))) (by decide +kernel)
private theorem row14591 : Covered 14591 14592 :=
  one (certified_pair (j:=14591) (d:=81) p3407056817 p3407056979 (by decide +kernel))
private theorem p23663359 : Nat.Prime 23663359 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (811, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p3407523697 : Nat.Prime 3407523697 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (23663359, 1)]) (.cons p2 (.cons p3 (.cons p23663359 .nil))) (by decide +kernel)
private theorem p53201 : Nat.Prime 53201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3407524051 : Nat.Prime 3407524051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (61, 1), (53201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 (.cons p53201 .nil)))))) (by decide +kernel)
private theorem row14592 : Covered 14592 14593 :=
  one (certified_pair (j:=14592) (d:=177) p3407523697 p3407524051 (by decide +kernel))
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p224033 : Nat.Prime 224033 :=
  certified_prime (a:=3) (f:=[(2, 5), (7001, 1)]) (.cons p2 (.cons p7001 .nil)) (by decide +kernel)
private theorem p3407989997 : Nat.Prime 3407989997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3803, 1), (224033, 1)]) (.cons p2 (.cons p3803 (.cons p224033 .nil))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p301219 : Nat.Prime 301219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p823 .nil)))) (by decide +kernel)
private theorem p3407991767 : Nat.Prime 3407991767 :=
  certified_prime (a:=5) (f:=[(2, 1), (5657, 1), (301219, 1)]) (.cons p2 (.cons p5657 (.cons p301219 .nil))) (by decide +kernel)
private theorem row14593 : Covered 14593 14594 :=
  one (certified_pair (j:=14593) (d:=885) p3407989997 p3407991767 (by decide +kernel))
private theorem p638527 : Nat.Prime 638527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p661 .nil))))) (by decide +kernel)
private theorem p3408457127 : Nat.Prime 3408457127 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (157, 1), (638527, 1)]) (.cons p2 (.cons p17 (.cons p157 (.cons p638527 .nil)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p34157 : Nat.Prime 34157 :=
  certified_prime (a:=2) (f:=[(2, 2), (8539, 1)]) (.cons p2 (.cons p8539 .nil)) (by decide +kernel)
private theorem p3408458717 : Nat.Prime 3408458717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (101, 1), (34157, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p101 (.cons p34157 .nil))))) (by decide +kernel)
private theorem row14594 : Covered 14594 14595 :=
  one (certified_pair (j:=14594) (d:=795) p3408457127 p3408458717 (by decide +kernel))
private theorem p3408924487 : Nat.Prime 3408924487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (967, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p967 (.cons p1723 .nil)))))) (by decide +kernel)
private theorem p28057 : Nat.Prime 28057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 .nil)))) (by decide +kernel)
private theorem p3408925501 : Nat.Prime 3408925501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (5, 3), (28057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p28057 .nil)))) (by decide +kernel)
private theorem row14595 : Covered 14595 14596 :=
  one (certified_pair (j:=14595) (d:=507) p3408924487 p3408925501 (by decide +kernel))
private theorem p1114909 : Nat.Prime 1114909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p3409391723 : Nat.Prime 3409391723 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (139, 1), (1114909, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p1114909 .nil)))) (by decide +kernel)
private theorem p3409392473 : Nat.Prime 3409392473 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (881, 1), (4987, 1)]) (.cons p2 (.cons p97 (.cons p881 (.cons p4987 .nil)))) (by decide +kernel)
private theorem row14596 : Covered 14596 14597 :=
  one (certified_pair (j:=14596) (d:=375) p3409391723 p3409392473 (by decide +kernel))
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p28031 : Nat.Prime 28031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (2803, 1)]) (.cons p2 (.cons p5 (.cons p2803 .nil))) (by decide +kernel)
private theorem p3409859027 : Nat.Prime 3409859027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8689, 1), (28031, 1)]) (.cons p2 (.cons p7 (.cons p8689 (.cons p28031 .nil)))) (by decide +kernel)
private theorem p3409859441 : Nat.Prime 3409859441 :=
  certified_prime (a:=11) (f:=[(2, 4), (5, 1), (13, 1), (29, 1), (167, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p167 (.cons p677 .nil)))))) (by decide +kernel)
private theorem row14597 : Covered 14597 14598 :=
  one (certified_pair (j:=14597) (d:=207) p3409859027 p3409859441 (by decide +kernel))
private theorem p931783 : Nat.Prime 931783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p9317831 : Nat.Prime 9317831 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (931783, 1)]) (.cons p2 (.cons p5 (.cons p931783 .nil))) (by decide +kernel)
private theorem p3410326147 : Nat.Prime 3410326147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (9317831, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p9317831 .nil)))) (by decide +kernel)
private theorem p11701 : Nat.Prime 11701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3410326657 : Nat.Prime 3410326657 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 2), (11, 1), (23, 1), (11701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p11701 .nil))))) (by decide +kernel)
private theorem row14598 : Covered 14598 14599 :=
  one (certified_pair (j:=14598) (d:=255) p3410326147 p3410326657 (by decide +kernel))
private theorem p177553 : Nat.Prime 177553 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p3410793131 : Nat.Prime 3410793131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (113, 1), (177553, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p113 (.cons p177553 .nil))))) (by decide +kernel)
private theorem p219881 : Nat.Prime 219881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p239 .nil)))) (by decide +kernel)
private theorem p3410794073 : Nat.Prime 3410794073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (277, 1), (219881, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p219881 .nil)))) (by decide +kernel)
private theorem row14599 : Covered 14599 14600 :=
  one (certified_pair (j:=14599) (d:=471) p3410793131 p3410794073 (by decide +kernel))
private theorem p61843 : Nat.Prime 61843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p937 .nil)))) (by decide +kernel)
private theorem p4329011 : Nat.Prime 4329011 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61843, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61843 .nil)))) (by decide +kernel)
private theorem p3411260669 : Nat.Prime 3411260669 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (4329011, 1)]) (.cons p2 (.cons p197 (.cons p4329011 .nil))) (by decide +kernel)
private theorem p24169 : Nat.Prime 24169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p70571 : Nat.Prime 70571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7057, 1)]) (.cons p2 (.cons p5 (.cons p7057 .nil))) (by decide +kernel)
private theorem p3411260999 : Nat.Prime 3411260999 :=
  certified_prime (a:=11) (f:=[(2, 1), (24169, 1), (70571, 1)]) (.cons p2 (.cons p24169 (.cons p70571 .nil))) (by decide +kernel)
private theorem row14600 : Covered 14600 14601 :=
  one (certified_pair (j:=14600) (d:=165) p3411260669 p3411260999 (by decide +kernel))
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p896879 : Nat.Prime 896879 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (6143, 1)]) (.cons p2 (.cons p73 (.cons p6143 .nil))) (by decide +kernel)
private theorem p3411727717 : Nat.Prime 3411727717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (317, 1), (896879, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p896879 .nil)))) (by decide +kernel)
private theorem p405001 : Nat.Prime 405001 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 4), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p63180157 : Nat.Prime 63180157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (405001, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p405001 .nil)))) (by decide +kernel)
private theorem p3411728479 : Nat.Prime 3411728479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (63180157, 1)]) (.cons p2 (.cons p3 (.cons p63180157 .nil))) (by decide +kernel)
private theorem row14601 : Covered 14601 14602 :=
  one (certified_pair (j:=14601) (d:=381) p3411727717 p3411728479 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p129289 : Nat.Prime 129289 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5387, 1)]) (.cons p2 (.cons p3 (.cons p5387 .nil))) (by decide +kernel)
private theorem p3412195289 : Nat.Prime 3412195289 :=
  certified_prime (a:=3) (f:=[(2, 3), (3299, 1), (129289, 1)]) (.cons p2 (.cons p3299 (.cons p129289 .nil))) (by decide +kernel)
private theorem p3412195499 : Nat.Prime 3412195499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (59, 1), (983, 1), (1279, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p983 (.cons p1279 .nil))))) (by decide +kernel)
private theorem row14602 : Covered 14602 14603 :=
  one (certified_pair (j:=14602) (d:=105) p3412195289 p3412195499 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p433079 : Nat.Prime 433079 :=
  certified_prime (a:=11) (f:=[(2, 1), (79, 1), (2741, 1)]) (.cons p2 (.cons p79 (.cons p2741 .nil))) (by decide +kernel)
private theorem p3412662521 : Nat.Prime 3412662521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (197, 1), (433079, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p433079 .nil)))) (by decide +kernel)
private theorem p3412662923 : Nat.Prime 3412662923 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (43, 1), (107, 1), (131, 1), (149, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p107 (.cons p131 (.cons p149 .nil)))))) (by decide +kernel)
private theorem row14603 : Covered 14603 14604 :=
  one (certified_pair (j:=14603) (d:=201) p3412662521 p3412662923 (by decide +kernel))
private theorem p221603 : Nat.Prime 221603 :=
  certified_prime (a:=2) (f:=[(2, 1), (179, 1), (619, 1)]) (.cons p2 (.cons p179 (.cons p619 .nil))) (by decide +kernel)
private theorem p3413129407 : Nat.Prime 3413129407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (151, 1), (221603, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p151 (.cons p221603 .nil))))) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3413130757 : Nat.Prime 3413130757 :=
  certified_prime (a:=26) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (181, 1), (7741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p181 (.cons p7741 .nil)))))) (by decide +kernel)
private theorem row14604 : Covered 14604 14605 :=
  one (certified_pair (j:=14604) (d:=675) p3413129407 p3413130757 (by decide +kernel))
private theorem p1111921 : Nat.Prime 1111921 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (41, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p113 .nil))))) (by decide +kernel)
private theorem p3413597471 : Nat.Prime 3413597471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (307, 1), (1111921, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p1111921 .nil)))) (by decide +kernel)
private theorem p3413597477 : Nat.Prime 3413597477 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 2), (223, 2)]) (.cons p2 (.cons p131 (.cons p223 .nil))) (by decide +kernel)
private theorem row14605 : Covered 14605 14606 :=
  one (certified_pair (j:=14605) (d:=3) p3413597471 p3413597477 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4527937 : Nat.Prime 4527937 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (7, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p3414064499 : Nat.Prime 3414064499 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (4527937, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p4527937 .nil)))) (by decide +kernel)
private theorem p242201 : Nat.Prime 242201 :=
  certified_prime (a:=12) (f:=[(2, 3), (5, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p3414065297 : Nat.Prime 3414065297 :=
  certified_prime (a:=3) (f:=[(2, 4), (881, 1), (242201, 1)]) (.cons p2 (.cons p881 (.cons p242201 .nil))) (by decide +kernel)
private theorem row14606 : Covered 14606 14607 :=
  one (certified_pair (j:=14606) (d:=399) p3414064499 p3414065297 (by decide +kernel))
private theorem p5220997 : Nat.Prime 5220997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (37, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p3414532039 : Nat.Prime 3414532039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (109, 1), (5220997, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p5220997 .nil)))) (by decide +kernel)
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p2240507 : Nat.Prime 2240507 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (11549, 1)]) (.cons p2 (.cons p97 (.cons p11549 .nil))) (by decide +kernel)
private theorem p3414532669 : Nat.Prime 3414532669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (2240507, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p2240507 .nil)))) (by decide +kernel)
private theorem row14607 : Covered 14607 14608 :=
  one (certified_pair (j:=14607) (d:=315) p3414532039 p3414532669 (by decide +kernel))
private theorem p41233 : Nat.Prime 41233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p859 .nil))) (by decide +kernel)
private theorem p41411 : Nat.Prime 41411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p101 .nil)))) (by decide +kernel)
private theorem p3414999527 : Nat.Prime 3414999527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41233, 1), (41411, 1)]) (.cons p2 (.cons p41233 (.cons p41411 .nil))) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p89501 : Nat.Prime 89501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p3415000157 : Nat.Prime 3415000157 :=
  certified_prime (a:=2) (f:=[(2, 2), (9539, 1), (89501, 1)]) (.cons p2 (.cons p9539 (.cons p89501 .nil))) (by decide +kernel)
private theorem row14608 : Covered 14608 14609 :=
  one (certified_pair (j:=14608) (d:=315) p3414999527 p3415000157 (by decide +kernel))
private theorem p1098221 : Nat.Prime 1098221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p3415467311 : Nat.Prime 3415467311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (311, 1), (1098221, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p1098221 .nil)))) (by decide +kernel)
private theorem p3415467413 : Nat.Prime 3415467413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (139, 1), (439, 1), (1999, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p439 (.cons p1999 .nil))))) (by decide +kernel)
private theorem row14609 : Covered 14609 14610 :=
  one (certified_pair (j:=14609) (d:=51) p3415467311 p3415467413 (by decide +kernel))
private theorem p27110593 : Nat.Prime 27110593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (29, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p541 .nil)))) (by decide +kernel)
private theorem p3415934719 : Nat.Prime 3415934719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (27110593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27110593 .nil)))) (by decide +kernel)
private theorem p111109 : Nat.Prime 111109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p197 .nil)))) (by decide +kernel)
private theorem p284661259 : Nat.Prime 284661259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (111109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p111109 .nil))))) (by decide +kernel)
private theorem p3415935109 : Nat.Prime 3415935109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (284661259, 1)]) (.cons p2 (.cons p3 (.cons p284661259 .nil))) (by decide +kernel)
private theorem row14610 : Covered 14610 14611 :=
  one (certified_pair (j:=14610) (d:=195) p3415934719 p3415935109 (by decide +kernel))
private theorem p39733 : Nat.Prime 39733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p3416402273 : Nat.Prime 3416402273 :=
  certified_prime (a:=3) (f:=[(2, 5), (2687, 1), (39733, 1)]) (.cons p2 (.cons p2687 (.cons p39733 .nil))) (by decide +kernel)
private theorem p45757 : Nat.Prime 45757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1647253 : Nat.Prime 1647253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (45757, 1)]) (.cons p2 (.cons p3 (.cons p45757 .nil))) (by decide +kernel)
private theorem p3416402723 : Nat.Prime 3416402723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (61, 1), (1647253, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p1647253 .nil)))) (by decide +kernel)
private theorem row14611 : Covered 14611 14612 :=
  one (certified_pair (j:=14611) (d:=225) p3416402273 p3416402723 (by decide +kernel))
private theorem p427108753 : Nat.Prime 427108753 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (29, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 (.cons p769 .nil)))))) (by decide +kernel)
private theorem p1708435013 : Nat.Prime 1708435013 :=
  certified_prime (a:=2) (f:=[(2, 2), (427108753, 1)]) (.cons p2 (.cons p427108753 .nil)) (by decide +kernel)
private theorem p3416870027 : Nat.Prime 3416870027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1708435013, 1)]) (.cons p2 (.cons p1708435013 .nil)) (by decide +kernel)
private theorem p3416870201 : Nat.Prime 3416870201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (89, 1), (139, 1), (1381, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p139 (.cons p1381 .nil))))) (by decide +kernel)
private theorem row14612 : Covered 14612 14613 :=
  one (certified_pair (j:=14612) (d:=87) p3416870027 p3416870201 (by decide +kernel))
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p3417337687 : Nat.Prime 3417337687 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (601, 1), (3659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p601 (.cons p3659 .nil)))))) (by decide +kernel)
private theorem p958849 : Nat.Prime 958849 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3417337837 : Nat.Prime 3417337837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (11, 1), (958849, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p958849 .nil)))) (by decide +kernel)
private theorem row14613 : Covered 14613 14614 :=
  one (certified_pair (j:=14613) (d:=75) p3417337687 p3417337837 (by decide +kernel))
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p23743 : Nat.Prime 23743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p3417804851 : Nat.Prime 3417804851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (2879, 1), (23743, 1)]) (.cons p2 (.cons p5 (.cons p2879 (.cons p23743 .nil)))) (by decide +kernel)
private theorem p303859 : Nat.Prime 303859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p331 .nil)))) (by decide +kernel)
private theorem p3417806033 : Nat.Prime 3417806033 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (37, 1), (303859, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p303859 .nil)))) (by decide +kernel)
private theorem row14614 : Covered 14614 14615 :=
  one (certified_pair (j:=14614) (d:=591) p3417804851 p3417806033 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p1278337 : Nat.Prime 1278337 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (3329, 1)]) (.cons p2 (.cons p3 (.cons p3329 .nil))) (by decide +kernel)
private theorem p3418273139 : Nat.Prime 3418273139 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (191, 1), (1278337, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p1278337 .nil)))) (by decide +kernel)
private theorem p213642073 : Nat.Prime 213642073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (29, 1), (47, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p47 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p3418273169 : Nat.Prime 3418273169 :=
  certified_prime (a:=3) (f:=[(2, 4), (213642073, 1)]) (.cons p2 (.cons p213642073 .nil)) (by decide +kernel)
private theorem row14615 : Covered 14615 14616 :=
  one (certified_pair (j:=14615) (d:=15) p3418273139 p3418273169 (by decide +kernel))
private theorem p6061597 : Nat.Prime 6061597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (463, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p3418740709 : Nat.Prime 3418740709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (6061597, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p6061597 .nil)))) (by decide +kernel)
private theorem p1055167 : Nat.Prime 1055167 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (37, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p97 .nil))))) (by decide +kernel)
private theorem p569790181 : Nat.Prime 569790181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (1055167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1055167 .nil)))) (by decide +kernel)
private theorem p3418741087 : Nat.Prime 3418741087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (569790181, 1)]) (.cons p2 (.cons p3 (.cons p569790181 .nil))) (by decide +kernel)
private theorem row14616 : Covered 14616 14617 :=
  one (certified_pair (j:=14616) (d:=189) p3418740709 p3418741087 (by decide +kernel))
private theorem p29581 : Nat.Prime 29581 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p3419208629 : Nat.Prime 3419208629 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (37, 1), (71, 1), (29581, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p71 (.cons p29581 .nil))))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p1308037 : Nat.Prime 1308037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (5737, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5737 .nil)))) (by decide +kernel)
private theorem p3419208719 : Nat.Prime 3419208719 :=
  certified_prime (a:=11) (f:=[(2, 1), (1307, 1), (1308037, 1)]) (.cons p2 (.cons p1307 (.cons p1308037 .nil))) (by decide +kernel)
private theorem row14617 : Covered 14617 14618 :=
  one (certified_pair (j:=14617) (d:=45) p3419208629 p3419208719 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p13999 : Nat.Prime 13999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p1709837861 : Nat.Prime 1709837861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (197, 1), (13999, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p197 (.cons p13999 .nil))))) (by decide +kernel)
private theorem p3419675723 : Nat.Prime 3419675723 :=
  certified_prime (a:=2) (f:=[(2, 1), (1709837861, 1)]) (.cons p2 (.cons p1709837861 .nil)) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p3419677241 : Nat.Prime 3419677241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (3371, 1), (3623, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3371 (.cons p3623 .nil))))) (by decide +kernel)
private theorem row14618 : Covered 14618 14619 :=
  one (certified_pair (j:=14618) (d:=759) p3419675723 p3419677241 (by decide +kernel))
private theorem p39607 : Nat.Prime 39607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p20357999 : Nat.Prime 20357999 :=
  certified_prime (a:=7) (f:=[(2, 1), (257, 1), (39607, 1)]) (.cons p2 (.cons p257 (.cons p39607 .nil))) (by decide +kernel)
private theorem p40715999 : Nat.Prime 40715999 :=
  certified_prime (a:=7) (f:=[(2, 1), (20357999, 1)]) (.cons p2 (.cons p20357999 .nil)) (by decide +kernel)
private theorem p3420143917 : Nat.Prime 3420143917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (40715999, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p40715999 .nil)))) (by decide +kernel)
private theorem p34673 : Nat.Prime 34673 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p570024121 : Nat.Prime 570024121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (137, 1), (34673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p34673 .nil))))) (by decide +kernel)
private theorem p3420144727 : Nat.Prime 3420144727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (570024121, 1)]) (.cons p2 (.cons p3 (.cons p570024121 .nil))) (by decide +kernel)
private theorem row14619 : Covered 14619 14620 :=
  one (certified_pair (j:=14619) (d:=405) p3420143917 p3420144727 (by decide +kernel))
private theorem p325153 : Nat.Prime 325153 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1129 .nil))) (by decide +kernel)
private theorem p1300613 : Nat.Prime 1300613 :=
  certified_prime (a:=2) (f:=[(2, 2), (325153, 1)]) (.cons p2 (.cons p325153 .nil)) (by decide +kernel)
private theorem p3420612191 : Nat.Prime 3420612191 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (263, 1), (1300613, 1)]) (.cons p2 (.cons p5 (.cons p263 (.cons p1300613 .nil)))) (by decide +kernel)
private theorem p14621 : Nat.Prime 14621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p29243 : Nat.Prime 29243 :=
  certified_prime (a:=2) (f:=[(2, 1), (14621, 1)]) (.cons p2 (.cons p14621 .nil)) (by decide +kernel)
private theorem p3420612197 : Nat.Prime 3420612197 :=
  certified_prime (a:=2) (f:=[(2, 2), (29243, 2)]) (.cons p2 (.cons p29243 .nil)) (by decide +kernel)
private theorem row14620 : Covered 14620 14621 :=
  one (certified_pair (j:=14620) (d:=3) p3420612191 p3420612197 (by decide +kernel))
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p155503639 : Nat.Prime 155503639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 2), (2659, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2659 .nil)))) (by decide +kernel)
private theorem p3421080059 : Nat.Prime 3421080059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (155503639, 1)]) (.cons p2 (.cons p11 (.cons p155503639 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p21817 : Nat.Prime 21817 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3421080137 : Nat.Prime 3421080137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (1153, 1), (21817, 1)]) (.cons p2 (.cons p17 (.cons p1153 (.cons p21817 .nil)))) (by decide +kernel)
private theorem row14621 : Covered 14621 14622 :=
  one (certified_pair (j:=14621) (d:=39) p3421080059 p3421080137 (by decide +kernel))
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3421547461 : Nat.Prime 3421547461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (1949, 1), (3251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1949 (.cons p3251 .nil))))) (by decide +kernel)
private theorem p993481 : Nat.Prime 993481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p487 .nil))))) (by decide +kernel)
private theorem p81465443 : Nat.Prime 81465443 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (993481, 1)]) (.cons p2 (.cons p41 (.cons p993481 .nil))) (by decide +kernel)
private theorem p3421548607 : Nat.Prime 3421548607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (81465443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p81465443 .nil)))) (by decide +kernel)
private theorem row14622 : Covered 14622 14623 :=
  one (certified_pair (j:=14622) (d:=573) p3421547461 p3421548607 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p3422015297 : Nat.Prime 3422015297 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (2207, 1), (3461, 1)]) (.cons p2 (.cons p7 (.cons p2207 (.cons p3461 .nil)))) (by decide +kernel)
private theorem p276907 : Nat.Prime 276907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p347 .nil))))) (by decide +kernel)
private theorem p3422016707 : Nat.Prime 3422016707 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (167, 1), (276907, 1)]) (.cons p2 (.cons p37 (.cons p167 (.cons p276907 .nil)))) (by decide +kernel)
private theorem row14623 : Covered 14623 14624 :=
  one (certified_pair (j:=14623) (d:=705) p3422015297 p3422016707 (by decide +kernel))
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3422483891 : Nat.Prime 3422483891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (1021, 1), (6841, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1021 (.cons p6841 .nil))))) (by decide +kernel)
private theorem p16189 : Nat.Prime 16189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3422484113 : Nat.Prime 3422484113 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (181, 1), (16189, 1)]) (.cons p2 (.cons p73 (.cons p181 (.cons p16189 .nil)))) (by decide +kernel)
private theorem row14624 : Covered 14624 14625 :=
  one (certified_pair (j:=14624) (d:=111) p3422483891 p3422484113 (by decide +kernel))
private theorem p127913 : Nat.Prime 127913 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (271, 1)]) (.cons p2 (.cons p59 (.cons p271 .nil))) (by decide +kernel)
private theorem p57049199 : Nat.Prime 57049199 :=
  certified_prime (a:=7) (f:=[(2, 1), (223, 1), (127913, 1)]) (.cons p2 (.cons p223 (.cons p127913 .nil))) (by decide +kernel)
private theorem p114098399 : Nat.Prime 114098399 :=
  certified_prime (a:=7) (f:=[(2, 1), (57049199, 1)]) (.cons p2 (.cons p57049199 .nil)) (by decide +kernel)
private theorem p3422951971 : Nat.Prime 3422951971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (114098399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p114098399 .nil)))) (by decide +kernel)
private theorem p758633 : Nat.Prime 758633 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (19, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p3422952097 : Nat.Prime 3422952097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (47, 1), (758633, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p758633 .nil)))) (by decide +kernel)
private theorem row14625 : Covered 14625 14626 :=
  one (certified_pair (j:=14625) (d:=63) p3422951971 p3422952097 (by decide +kernel))
private theorem p23081 : Nat.Prime 23081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p577 .nil))) (by decide +kernel)
private theorem p74161 : Nat.Prime 74161 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p3423420083 : Nat.Prime 3423420083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23081, 1), (74161, 1)]) (.cons p2 (.cons p23081 (.cons p74161 .nil))) (by decide +kernel)
private theorem p30566251 : Nat.Prime 30566251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 4), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p3423420113 : Nat.Prime 3423420113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (30566251, 1)]) (.cons p2 (.cons p7 (.cons p30566251 .nil))) (by decide +kernel)
private theorem row14626 : Covered 14626 14627 :=
  one (certified_pair (j:=14626) (d:=15) p3423420083 p3423420113 (by decide +kernel))
private theorem p27457 : Nat.Prime 27457 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11806511 : Nat.Prime 11806511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (43, 1), (27457, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p27457 .nil)))) (by decide +kernel)
private theorem p3423888191 : Nat.Prime 3423888191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (29, 1), (11806511, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p11806511 .nil)))) (by decide +kernel)
private theorem p3423888197 : Nat.Prime 3423888197 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (1721, 2)]) (.cons p2 (.cons p17 (.cons p1721 .nil))) (by decide +kernel)
private theorem row14627 : Covered 14627 14628 :=
  one (certified_pair (j:=14627) (d:=3) p3423888191 p3423888197 (by decide +kernel))
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4259149 : Nat.Prime 4259149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (4999, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p3424355797 : Nat.Prime 3424355797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (4259149, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p4259149 .nil)))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p153421 : Nat.Prime 153421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p47560511 : Nat.Prime 47560511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (31, 1), (153421, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p153421 .nil)))) (by decide +kernel)
private theorem p95121023 : Nat.Prime 95121023 :=
  certified_prime (a:=5) (f:=[(2, 1), (47560511, 1)]) (.cons p2 (.cons p47560511 .nil)) (by decide +kernel)
private theorem p190242047 : Nat.Prime 190242047 :=
  certified_prime (a:=5) (f:=[(2, 1), (95121023, 1)]) (.cons p2 (.cons p95121023 .nil)) (by decide +kernel)
private theorem p3424356847 : Nat.Prime 3424356847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (190242047, 1)]) (.cons p2 (.cons p3 (.cons p190242047 .nil))) (by decide +kernel)
private theorem row14628 : Covered 14628 14629 :=
  one (certified_pair (j:=14628) (d:=525) p3424355797 p3424356847 (by decide +kernel))
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p22343 : Nat.Prime 22343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11171, 1)]) (.cons p2 (.cons p11171 .nil)) (by decide +kernel)
private theorem p38321 : Nat.Prime 38321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p479 .nil))) (by decide +kernel)
private theorem p3424824413 : Nat.Prime 3424824413 :=
  certified_prime (a:=2) (f:=[(2, 2), (22343, 1), (38321, 1)]) (.cons p2 (.cons p22343 (.cons p38321 .nil))) (by decide +kernel)
private theorem p9785213 : Nat.Prime 9785213 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (31, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p47 (.cons p73 .nil))))) (by decide +kernel)
private theorem p3424824551 : Nat.Prime 3424824551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (9785213, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9785213 .nil)))) (by decide +kernel)
private theorem row14629 : Covered 14629 14630 :=
  one (certified_pair (j:=14629) (d:=69) p3424824413 p3424824551 (by decide +kernel))
private theorem p1602101 : Nat.Prime 1602101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p433 .nil)))) (by decide +kernel)
private theorem p3425291939 : Nat.Prime 3425291939 :=
  certified_prime (a:=2) (f:=[(2, 1), (1069, 1), (1602101, 1)]) (.cons p2 (.cons p1069 (.cons p1602101 .nil))) (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p10937 : Nat.Prime 10937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1367, 1)]) (.cons p2 (.cons p1367 .nil)) (by decide +kernel)
private theorem p3425293409 : Nat.Prime 3425293409 :=
  certified_prime (a:=3) (f:=[(2, 5), (9787, 1), (10937, 1)]) (.cons p2 (.cons p9787 (.cons p10937 .nil))) (by decide +kernel)
private theorem row14630 : Covered 14630 14631 :=
  one (certified_pair (j:=14630) (d:=735) p3425291939 p3425293409 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p1288849 : Nat.Prime 1288849 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (11, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p3425760643 : Nat.Prime 3425760643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1), (1288849, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p1288849 .nil)))) (by decide +kernel)
private theorem p6287 : Nat.Prime 6287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p449 .nil))) (by decide +kernel)
private theorem p3425761153 : Nat.Prime 3425761153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (11, 1), (43, 1), (6287, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p6287 .nil))))) (by decide +kernel)
private theorem row14631 : Covered 14631 14632 :=
  one (certified_pair (j:=14631) (d:=255) p3425760643 p3425761153 (by decide +kernel))
private theorem p14627 : Nat.Prime 14627 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p71 (.cons p103 .nil))) (by decide +kernel)
private theorem p5616769 : Nat.Prime 5616769 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (14627, 1)]) (.cons p2 (.cons p3 (.cons p14627 .nil))) (by decide +kernel)
private theorem p3426229091 : Nat.Prime 3426229091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (5616769, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p5616769 .nil)))) (by decide +kernel)
private theorem p6863 : Nat.Prime 6863 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p15601 : Nat.Prime 15601 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3426229217 : Nat.Prime 3426229217 :=
  certified_prime (a:=3) (f:=[(2, 5), (6863, 1), (15601, 1)]) (.cons p2 (.cons p6863 (.cons p15601 .nil))) (by decide +kernel)
private theorem row14632 : Covered 14632 14633 :=
  one (certified_pair (j:=14632) (d:=63) p3426229091 p3426229217 (by decide +kernel))
private theorem p60757 : Nat.Prime 60757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1458169 : Nat.Prime 1458169 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (60757, 1)]) (.cons p2 (.cons p3 (.cons p60757 .nil))) (by decide +kernel)
private theorem p3426697151 : Nat.Prime 3426697151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (47, 1), (1458169, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1458169 .nil)))) (by decide +kernel)
private theorem p39139 : Nat.Prime 39139 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p593 .nil)))) (by decide +kernel)
private theorem p856674433 : Nat.Prime 856674433 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (19, 1), (39139, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p39139 .nil)))) (by decide +kernel)
private theorem p3426697733 : Nat.Prime 3426697733 :=
  certified_prime (a:=2) (f:=[(2, 2), (856674433, 1)]) (.cons p2 (.cons p856674433 .nil)) (by decide +kernel)
private theorem row14633 : Covered 14633 14634 :=
  one (certified_pair (j:=14633) (d:=291) p3426697151 p3426697733 (by decide +kernel))
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1613543 : Nat.Prime 1613543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (5011, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p5011 .nil)))) (by decide +kernel)
private theorem p3427165333 : Nat.Prime 3427165333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (59, 1), (1613543, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1613543 .nil)))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p16319839 : Nat.Prime 16319839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (821, 1), (3313, 1)]) (.cons p2 (.cons p3 (.cons p821 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p3427166191 : Nat.Prime 3427166191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (16319839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p16319839 .nil))))) (by decide +kernel)
private theorem row14634 : Covered 14634 14635 :=
  one (certified_pair (j:=14634) (d:=429) p3427165333 p3427166191 (by decide +kernel))
private theorem p36919 : Nat.Prime 36919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 .nil)))) (by decide +kernel)
private theorem p3427633799 : Nat.Prime 3427633799 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (761, 1), (36919, 1)]) (.cons p2 (.cons p61 (.cons p761 (.cons p36919 .nil)))) (by decide +kernel)
private theorem p45100453 : Nat.Prime 45100453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 2), (29, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p359 .nil))))) (by decide +kernel)
private theorem p3427634429 : Nat.Prime 3427634429 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (45100453, 1)]) (.cons p2 (.cons p19 (.cons p45100453 .nil))) (by decide +kernel)
private theorem row14635 : Covered 14635 14636 :=
  one (certified_pair (j:=14635) (d:=315) p3427633799 p3427634429 (by decide +kernel))
private theorem p1913003 : Nat.Prime 1913003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p457 .nil))))) (by decide +kernel)
private theorem p3826007 : Nat.Prime 3826007 :=
  certified_prime (a:=5) (f:=[(2, 1), (1913003, 1)]) (.cons p2 (.cons p1913003 .nil)) (by decide +kernel)
private theorem p30608057 : Nat.Prime 30608057 :=
  certified_prime (a:=3) (f:=[(2, 3), (3826007, 1)]) (.cons p2 (.cons p3826007 .nil)) (by decide +kernel)
private theorem p1714051193 : Nat.Prime 1714051193 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (30608057, 1)]) (.cons p2 (.cons p7 (.cons p30608057 .nil))) (by decide +kernel)
private theorem p3428102387 : Nat.Prime 3428102387 :=
  certified_prime (a:=2) (f:=[(2, 1), (1714051193, 1)]) (.cons p2 (.cons p1714051193 .nil)) (by decide +kernel)
private theorem p315547 : Nat.Prime 315547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p683 .nil))))) (by decide +kernel)
private theorem p3428102609 : Nat.Prime 3428102609 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (97, 1), (315547, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p315547 .nil)))) (by decide +kernel)
private theorem row14636 : Covered 14636 14637 :=
  one (certified_pair (j:=14636) (d:=111) p3428102387 p3428102609 (by decide +kernel))
private theorem p53087 : Nat.Prime 53087 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p3428570809 : Nat.Prime 3428570809 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (13, 1), (23, 1), (53087, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p53087 .nil))))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p1596169 : Nat.Prime 1596169 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3167 .nil)))) (by decide +kernel)
private theorem p571428503 : Nat.Prime 571428503 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (1596169, 1)]) (.cons p2 (.cons p179 (.cons p1596169 .nil))) (by decide +kernel)
private theorem p3428571019 : Nat.Prime 3428571019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (571428503, 1)]) (.cons p2 (.cons p3 (.cons p571428503 .nil))) (by decide +kernel)
private theorem row14637 : Covered 14637 14638 :=
  one (certified_pair (j:=14637) (d:=105) p3428570809 p3428571019 (by decide +kernel))
private theorem p342903931 : Nat.Prime 342903931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (227, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p227 (.cons p1171 .nil)))))) (by decide +kernel)
private theorem p3429039311 : Nat.Prime 3429039311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (342903931, 1)]) (.cons p2 (.cons p5 (.cons p342903931 .nil))) (by decide +kernel)
private theorem p1210819 : Nat.Prime 1210819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (127, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p227 .nil))))) (by decide +kernel)
private theorem p857259853 : Nat.Prime 857259853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (1210819, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1210819 .nil)))) (by decide +kernel)
private theorem p3429039413 : Nat.Prime 3429039413 :=
  certified_prime (a:=2) (f:=[(2, 2), (857259853, 1)]) (.cons p2 (.cons p857259853 .nil)) (by decide +kernel)
private theorem row14638 : Covered 14638 14639 :=
  one (certified_pair (j:=14638) (d:=51) p3429039311 p3429039413 (by decide +kernel))
private theorem p26393 : Nat.Prime 26393 :=
  certified_prime (a:=3) (f:=[(2, 3), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p3853379 : Nat.Prime 3853379 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (26393, 1)]) (.cons p2 (.cons p73 (.cons p26393 .nil))) (by decide +kernel)
private theorem p3429507311 : Nat.Prime 3429507311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (89, 1), (3853379, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p3853379 .nil)))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p206249 : Nat.Prime 206249 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p127 .nil)))) (by decide +kernel)
private theorem p3429508373 : Nat.Prime 3429508373 :=
  certified_prime (a:=2) (f:=[(2, 2), (4157, 1), (206249, 1)]) (.cons p2 (.cons p4157 (.cons p206249 .nil))) (by decide +kernel)
private theorem row14639 : Covered 14639 14640 :=
  one (certified_pair (j:=14639) (d:=531) p3429507311 p3429508373 (by decide +kernel))
private theorem p65837 : Nat.Prime 65837 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (151, 1)]) (.cons p2 (.cons p109 (.cons p151 .nil))) (by decide +kernel)
private theorem p3429976027 : Nat.Prime 3429976027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (457, 1), (65837, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p457 (.cons p65837 .nil))))) (by decide +kernel)
private theorem p56377 : Nat.Prime 56377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 5), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3429976681 : Nat.Prime 3429976681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (13, 2), (56377, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p56377 .nil))))) (by decide +kernel)
private theorem row14640 : Covered 14640 14641 :=
  one (certified_pair (j:=14640) (d:=327) p3429976027 p3429976681 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3430444763 : Nat.Prime 3430444763 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (2777, 1), (8461, 1)]) (.cons p2 (.cons p73 (.cons p2777 (.cons p8461 .nil)))) (by decide +kernel)
private theorem p91841 : Nat.Prime 91841 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3430445033 : Nat.Prime 3430445033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (29, 1), (91841, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29 (.cons p91841 .nil))))) (by decide +kernel)
private theorem row14641 : Covered 14641 14642 :=
  one (certified_pair (j:=14641) (d:=135) p3430444763 p3430445033 (by decide +kernel))
private theorem p11677 : Nat.Prime 11677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p3430912787 : Nat.Prime 3430912787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (677, 1), (11677, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p677 (.cons p11677 .nil))))) (by decide +kernel)
private theorem p3430914161 : Nat.Prime 3430914161 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (17, 1), (883, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p883 (.cons p2857 .nil))))) (by decide +kernel)
private theorem row14642 : Covered 14642 14643 :=
  one (certified_pair (j:=14642) (d:=687) p3430912787 p3430914161 (by decide +kernel))
private theorem p33641 : Nat.Prime 33641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p57189701 : Nat.Prime 57189701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 1), (33641, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p33641 .nil)))) (by decide +kernel)
private theorem p3431382061 : Nat.Prime 3431382061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (57189701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p57189701 .nil)))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p21859 : Nat.Prime 21859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p3431382103 : Nat.Prime 3431382103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (17, 1), (19, 1), (21859, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p21859 .nil))))) (by decide +kernel)
private theorem row14643 : Covered 14643 14644 :=
  one (certified_pair (j:=14643) (d:=21) p3431382061 p3431382103 (by decide +kernel))
private theorem p3431850701 : Nat.Prime 3431850701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (23, 1), (47, 1), (53, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p53 (.cons p599 .nil)))))) (by decide +kernel)
private theorem p20369 : Nat.Prime 20369 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (67, 1)]) (.cons p2 (.cons p19 (.cons p67 .nil))) (by decide +kernel)
private theorem p23505827 : Nat.Prime 23505827 :=
  certified_prime (a:=2) (f:=[(2, 1), (577, 1), (20369, 1)]) (.cons p2 (.cons p577 (.cons p20369 .nil))) (by decide +kernel)
private theorem p3431850743 : Nat.Prime 3431850743 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (23505827, 1)]) (.cons p2 (.cons p73 (.cons p23505827 .nil))) (by decide +kernel)
private theorem row14644 : Covered 14644 14645 :=
  one (certified_pair (j:=14644) (d:=21) p3431850701 p3431850743 (by decide +kernel))
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p3432317981 : Nat.Prime 3432317981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (271, 1), (6959, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p271 (.cons p6959 .nil)))))) (by decide +kernel)
private theorem p289843 : Nat.Prime 289843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p103 .nil))))) (by decide +kernel)
private theorem p3432320807 : Nat.Prime 3432320807 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (191, 1), (289843, 1)]) (.cons p2 (.cons p31 (.cons p191 (.cons p289843 .nil)))) (by decide +kernel)
private theorem row14645 : Covered 14645 14646 :=
  one (certified_pair (j:=14645) (d:=1413) p3432317981 p3432320807 (by decide +kernel))
private theorem p13187 : Nat.Prime 13187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p19 (.cons p347 .nil))) (by decide +kernel)
private theorem p3432787093 : Nat.Prime 3432787093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (1033, 1), (13187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1033 (.cons p13187 .nil))))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3432789103 : Nat.Prime 3432789103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (47, 1), (109, 1), (3851, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 (.cons p109 (.cons p3851 .nil)))))) (by decide +kernel)
private theorem row14646 : Covered 14646 14647 :=
  one (certified_pair (j:=14646) (d:=1005) p3432787093 p3432789103 (by decide +kernel))
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p3433256747 : Nat.Prime 3433256747 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (4397, 1), (5827, 1)]) (.cons p2 (.cons p67 (.cons p4397 (.cons p5827 .nil)))) (by decide +kernel)
private theorem p3731801 : Nat.Prime 3731801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (47, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p397 .nil)))) (by decide +kernel)
private theorem p3433256921 : Nat.Prime 3433256921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (3731801, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p3731801 .nil)))) (by decide +kernel)
private theorem row14647 : Covered 14647 14648 :=
  one (certified_pair (j:=14647) (d:=87) p3433256747 p3433256921 (by decide +kernel))
private theorem p23593 : Nat.Prime 23593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p983 .nil))) (by decide +kernel)
private theorem p3433725221 : Nat.Prime 3433725221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (383, 1), (23593, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p383 (.cons p23593 .nil))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p74646217 : Nat.Prime 74646217 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (83, 1), (12491, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p12491 .nil)))) (by decide +kernel)
private theorem p3433725983 : Nat.Prime 3433725983 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (74646217, 1)]) (.cons p2 (.cons p23 (.cons p74646217 .nil))) (by decide +kernel)
private theorem row14648 : Covered 14648 14649 :=
  one (certified_pair (j:=14648) (d:=381) p3433725221 p3433725983 (by decide +kernel))
private theorem p3815771 : Nat.Prime 3815771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p151 .nil))))) (by decide +kernel)
private theorem p3434193901 : Nat.Prime 3434193901 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 2), (3815771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3815771 .nil)))) (by decide +kernel)
private theorem p591287 : Nat.Prime 591287 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (1237, 1)]) (.cons p2 (.cons p239 (.cons p1237 .nil))) (by decide +kernel)
private theorem p572365817 : Nat.Prime 572365817 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (591287, 1)]) (.cons p2 (.cons p11 (.cons p591287 .nil))) (by decide +kernel)
private theorem p3434194903 : Nat.Prime 3434194903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (572365817, 1)]) (.cons p2 (.cons p3 (.cons p572365817 .nil))) (by decide +kernel)
private theorem row14649 : Covered 14649 14650 :=
  one (certified_pair (j:=14649) (d:=501) p3434193901 p3434194903 (by decide +kernel))
private theorem p399101 : Nat.Prime 399101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (13, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p307 .nil)))) (by decide +kernel)
private theorem p3434663207 : Nat.Prime 3434663207 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (331, 1), (399101, 1)]) (.cons p2 (.cons p13 (.cons p331 (.cons p399101 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p24533309 : Nat.Prime 24533309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1097, 1), (5591, 1)]) (.cons p2 (.cons p1097 (.cons p5591 .nil))) (by decide +kernel)
private theorem p3434663261 : Nat.Prime 3434663261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (24533309, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p24533309 .nil)))) (by decide +kernel)
private theorem row14650 : Covered 14650 14651 :=
  one (certified_pair (j:=14650) (d:=27) p3434663207 p3434663261 (by decide +kernel))
private theorem p25931 : Nat.Prime 25931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p2593 .nil))) (by decide +kernel)
private theorem p29613203 : Nat.Prime 29613203 :=
  certified_prime (a:=2) (f:=[(2, 1), (571, 1), (25931, 1)]) (.cons p2 (.cons p571 (.cons p25931 .nil))) (by decide +kernel)
private theorem p3435131549 : Nat.Prime 3435131549 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (29613203, 1)]) (.cons p2 (.cons p29 (.cons p29613203 .nil))) (by decide +kernel)
private theorem p1290433 : Nat.Prime 1290433 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p47 .nil))))) (by decide +kernel)
private theorem p3435132647 : Nat.Prime 3435132647 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 3), (1290433, 1)]) (.cons p2 (.cons p11 (.cons p1290433 .nil))) (by decide +kernel)
private theorem row14651 : Covered 14651 14652 :=
  one (certified_pair (j:=14651) (d:=549) p3435131549 p3435132647 (by decide +kernel))
private theorem p1487273 : Nat.Prime 1487273 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (59, 1), (137, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p137 .nil)))) (by decide +kernel)
private theorem p3435600631 : Nat.Prime 3435600631 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (1487273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p1487273 .nil)))))) (by decide +kernel)
private theorem p19853 : Nat.Prime 19853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (709, 1)]) (.cons p2 (.cons p7 (.cons p709 .nil))) (by decide +kernel)
private theorem p3435601357 : Nat.Prime 3435601357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (19, 1), (23, 1), (19853, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p23 (.cons p19853 .nil)))))) (by decide +kernel)
private theorem row14652 : Covered 14652 14653 :=
  one (certified_pair (j:=14652) (d:=363) p3435600631 p3435601357 (by decide +kernel))
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p13163 : Nat.Prime 13163 :=
  certified_prime (a:=2) (f:=[(2, 1), (6581, 1)]) (.cons p2 (.cons p6581 .nil)) (by decide +kernel)
private theorem p1718034761 : Nat.Prime 1718034761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (251, 1), (13163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p251 (.cons p13163 .nil))))) (by decide +kernel)
private theorem p3436069523 : Nat.Prime 3436069523 :=
  certified_prime (a:=2) (f:=[(2, 1), (1718034761, 1)]) (.cons p2 (.cons p1718034761 .nil)) (by decide +kernel)
private theorem p727981 : Nat.Prime 727981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1103 .nil))))) (by decide +kernel)
private theorem p3436070321 : Nat.Prime 3436070321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (59, 1), (727981, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p727981 .nil)))) (by decide +kernel)
private theorem row14653 : Covered 14653 14654 :=
  one (certified_pair (j:=14653) (d:=399) p3436069523 p3436070321 (by decide +kernel))
private theorem p1718269391 : Nat.Prime 1718269391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (59, 1), (163, 1), (1051, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p59 (.cons p163 (.cons p1051 .nil)))))) (by decide +kernel)
private theorem p3436538783 : Nat.Prime 3436538783 :=
  certified_prime (a:=5) (f:=[(2, 1), (1718269391, 1)]) (.cons p2 (.cons p1718269391 .nil)) (by decide +kernel)
private theorem p164743 : Nat.Prime 164743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (27457, 1)]) (.cons p2 (.cons p3 (.cons p27457 .nil))) (by decide +kernel)
private theorem p3436538981 : Nat.Prime 3436538981 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (149, 1), (164743, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p149 (.cons p164743 .nil))))) (by decide +kernel)
private theorem row14654 : Covered 14654 14655 :=
  one (certified_pair (j:=14654) (d:=99) p3436538783 p3436538981 (by decide +kernel))
private theorem p231823 : Nat.Prime 231823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 7), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p3437007799 : Nat.Prime 3437007799 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 1), (7, 1), (353, 1), (231823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 (.cons p231823 .nil))))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p73553 : Nat.Prime 73553 :=
  certified_prime (a:=3) (f:=[(2, 4), (4597, 1)]) (.cons p2 (.cons p4597 .nil)) (by decide +kernel)
private theorem p147107 : Nat.Prime 147107 :=
  certified_prime (a:=2) (f:=[(2, 1), (73553, 1)]) (.cons p2 (.cons p73553 .nil)) (by decide +kernel)
private theorem p3437007949 : Nat.Prime 3437007949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (59, 1), (147107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p147107 .nil))))) (by decide +kernel)
private theorem row14655 : Covered 14655 14656 :=
  one (certified_pair (j:=14655) (d:=75) p3437007799 p3437007949 (by decide +kernel))
private theorem p1856089 : Nat.Prime 1856089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (13, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p661 .nil)))) (by decide +kernel)
private theorem p3437476829 : Nat.Prime 3437476829 :=
  certified_prime (a:=2) (f:=[(2, 2), (463, 1), (1856089, 1)]) (.cons p2 (.cons p463 (.cons p1856089 .nil))) (by decide +kernel)
private theorem p59051 : Nat.Prime 59051 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (1181, 1)]) (.cons p2 (.cons p5 (.cons p1181 .nil))) (by decide +kernel)
private theorem p22321279 : Nat.Prime 22321279 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (7, 1), (59051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59051 .nil)))) (by decide +kernel)
private theorem p3437476967 : Nat.Prime 3437476967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (22321279, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p22321279 .nil)))) (by decide +kernel)
private theorem row14656 : Covered 14656 14657 :=
  one (certified_pair (j:=14656) (d:=69) p3437476829 p3437476967 (by decide +kernel))
private theorem p15139 : Nat.Prime 15139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p56773 : Nat.Prime 56773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3437945789 : Nat.Prime 3437945789 :=
  certified_prime (a:=2) (f:=[(2, 2), (15139, 1), (56773, 1)]) (.cons p2 (.cons p15139 (.cons p56773 .nil))) (by decide +kernel)
private theorem p4102561 : Nat.Prime 4102561 :=
  certified_prime (a:=39) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p3437946119 : Nat.Prime 3437946119 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1), (4102561, 1)]) (.cons p2 (.cons p419 (.cons p4102561 .nil))) (by decide +kernel)
private theorem row14657 : Covered 14657 14658 :=
  one (certified_pair (j:=14657) (d:=165) p3437945789 p3437946119 (by decide +kernel))
private theorem p359291 : Nat.Prime 359291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p3438414871 : Nat.Prime 3438414871 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (29, 1), (359291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p359291 .nil)))))) (by decide +kernel)
private theorem p286534601 : Nat.Prime 286534601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (139, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p139 (.cons p937 .nil))))) (by decide +kernel)
private theorem p3438415213 : Nat.Prime 3438415213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (286534601, 1)]) (.cons p2 (.cons p3 (.cons p286534601 .nil))) (by decide +kernel)
private theorem row14658 : Covered 14658 14659 :=
  one (certified_pair (j:=14658) (d:=171) p3438414871 p3438415213 (by decide +kernel))
private theorem p3438883841 : Nat.Prime 3438883841 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 1), (7, 1), (229, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p229 (.cons p419 .nil))))) (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p654029 : Nat.Prime 654029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (7109, 1)]) (.cons p2 (.cons p23 (.cons p7109 .nil))) (by decide +kernel)
private theorem p3438884483 : Nat.Prime 3438884483 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (239, 1), (654029, 1)]) (.cons p2 (.cons p11 (.cons p239 (.cons p654029 .nil)))) (by decide +kernel)
private theorem row14659 : Covered 14659 14660 :=
  one (certified_pair (j:=14659) (d:=321) p3438883841 p3438884483 (by decide +kernel))
private theorem p290879 : Nat.Prime 290879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (79, 1), (263, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p263 .nil)))) (by decide +kernel)
private theorem p1719676649 : Nat.Prime 1719676649 :=
  certified_prime (a:=3) (f:=[(2, 3), (739, 1), (290879, 1)]) (.cons p2 (.cons p739 (.cons p290879 .nil))) (by decide +kernel)
private theorem p3439353299 : Nat.Prime 3439353299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1719676649, 1)]) (.cons p2 (.cons p1719676649 .nil)) (by decide +kernel)
private theorem p303187 : Nat.Prime 303187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3439353329 : Nat.Prime 3439353329 :=
  certified_prime (a:=3) (f:=[(2, 4), (709, 1), (303187, 1)]) (.cons p2 (.cons p709 (.cons p303187 .nil))) (by decide +kernel)
private theorem row14660 : Covered 14660 14661 :=
  one (certified_pair (j:=14660) (d:=15) p3439353299 p3439353329 (by decide +kernel))
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3439821919 : Nat.Prime 3439821919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (5051, 1), (8731, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5051 (.cons p8731 .nil))))) (by decide +kernel)
private theorem p85313 : Nat.Prime 85313 :=
  certified_prime (a:=3) (f:=[(2, 6), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p1194383 : Nat.Prime 1194383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (85313, 1)]) (.cons p2 (.cons p7 (.cons p85313 .nil))) (by decide +kernel)
private theorem p95550641 : Nat.Prime 95550641 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (1194383, 1)]) (.cons p2 (.cons p5 (.cons p1194383 .nil))) (by decide +kernel)
private theorem p3439823077 : Nat.Prime 3439823077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (95550641, 1)]) (.cons p2 (.cons p3 (.cons p95550641 .nil))) (by decide +kernel)
private theorem row14661 : Covered 14661 14662 :=
  one (certified_pair (j:=14661) (d:=579) p3439821919 p3439823077 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p103511 : Nat.Prime 103511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p941 .nil)))) (by decide +kernel)
private theorem p3440291597 : Nat.Prime 3440291597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1187, 1), (103511, 1)]) (.cons p2 (.cons p7 (.cons p1187 (.cons p103511 .nil)))) (by decide +kernel)
private theorem p344029183 : Nat.Prime 344029183 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (107, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p107 (.cons p2069 .nil)))))) (by decide +kernel)
private theorem p3440291831 : Nat.Prime 3440291831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (344029183, 1)]) (.cons p2 (.cons p5 (.cons p344029183 .nil))) (by decide +kernel)
private theorem row14662 : Covered 14662 14663 :=
  one (certified_pair (j:=14662) (d:=117) p3440291597 p3440291831 (by decide +kernel))
private theorem p17159 : Nat.Prime 17159 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p373 .nil))) (by decide +kernel)
private theorem p34319 : Nat.Prime 34319 :=
  certified_prime (a:=19) (f:=[(2, 1), (17159, 1)]) (.cons p2 (.cons p17159 .nil)) (by decide +kernel)
private theorem p68639 : Nat.Prime 68639 :=
  certified_prime (a:=7) (f:=[(2, 1), (34319, 1)]) (.cons p2 (.cons p34319 .nil)) (by decide +kernel)
private theorem p137279 : Nat.Prime 137279 :=
  certified_prime (a:=7) (f:=[(2, 1), (68639, 1)]) (.cons p2 (.cons p68639 .nil)) (by decide +kernel)
private theorem p3440760857 : Nat.Prime 3440760857 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (241, 1), (137279, 1)]) (.cons p2 (.cons p13 (.cons p241 (.cons p137279 .nil)))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1720380533 : Nat.Prime 1720380533 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (3613, 1), (9157, 1)]) (.cons p2 (.cons p13 (.cons p3613 (.cons p9157 .nil)))) (by decide +kernel)
private theorem p3440761067 : Nat.Prime 3440761067 :=
  certified_prime (a:=2) (f:=[(2, 1), (1720380533, 1)]) (.cons p2 (.cons p1720380533 .nil)) (by decide +kernel)
private theorem row14663 : Covered 14663 14664 :=
  one (certified_pair (j:=14663) (d:=105) p3440760857 p3440761067 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p34127 : Nat.Prime 34127 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (151, 1)]) (.cons p2 (.cons p113 (.cons p151 .nil))) (by decide +kernel)
private theorem p3441230173 : Nat.Prime 3441230173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2801, 1), (34127, 1)]) (.cons p2 (.cons p3 (.cons p2801 (.cons p34127 .nil)))) (by decide +kernel)
private theorem p65027 : Nat.Prime 65027 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2340973 : Nat.Prime 2340973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (65027, 1)]) (.cons p2 (.cons p3 (.cons p65027 .nil))) (by decide +kernel)
private theorem p3441230311 : Nat.Prime 3441230311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (2340973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2340973 .nil))))) (by decide +kernel)
private theorem row14664 : Covered 14664 14665 :=
  one (certified_pair (j:=14664) (d:=69) p3441230173 p3441230311 (by decide +kernel))
private theorem p215106211 : Nat.Prime 215106211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (31, 1), (43, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p43 (.cons p163 .nil))))))) (by decide +kernel)
private theorem p3441699377 : Nat.Prime 3441699377 :=
  certified_prime (a:=3) (f:=[(2, 4), (215106211, 1)]) (.cons p2 (.cons p215106211 .nil)) (by decide +kernel)
private theorem p11149 : Nat.Prime 11149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p1003411 : Nat.Prime 1003411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11149 .nil)))) (by decide +kernel)
private theorem p3441699731 : Nat.Prime 3441699731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 3), (1003411, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1003411 .nil)))) (by decide +kernel)
private theorem row14665 : Covered 14665 14666 :=
  one (certified_pair (j:=14665) (d:=177) p3441699377 p3441699731 (by decide +kernel))
private theorem p15937 : Nat.Prime 15937 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3442168883 : Nat.Prime 3442168883 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (1367, 1), (15937, 1)]) (.cons p2 (.cons p79 (.cons p1367 (.cons p15937 .nil)))) (by decide +kernel)
private theorem p2364127 : Nat.Prime 2364127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (349, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p3442168913 : Nat.Prime 3442168913 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (13, 1), (2364127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2364127 .nil)))) (by decide +kernel)
private theorem row14666 : Covered 14666 14667 :=
  one (certified_pair (j:=14666) (d:=15) p3442168883 p3442168913 (by decide +kernel))
private theorem p59219 : Nat.Prime 59219 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1021, 1)]) (.cons p2 (.cons p29 (.cons p1021 .nil))) (by decide +kernel)
private theorem p3442637347 : Nat.Prime 3442637347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9689, 1), (59219, 1)]) (.cons p2 (.cons p3 (.cons p9689 (.cons p59219 .nil)))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p3442639201 : Nat.Prime 3442639201 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p1433 .nil))))))) (by decide +kernel)
private theorem row14667 : Covered 14667 14668 :=
  one (certified_pair (j:=14667) (d:=927) p3442637347 p3442639201 (by decide +kernel))
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p45197 : Nat.Prime 45197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11299, 1)]) (.cons p2 (.cons p11299 .nil)) (by decide +kernel)
private theorem p1721553731 : Nat.Prime 1721553731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (293, 1), (45197, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p293 (.cons p45197 .nil))))) (by decide +kernel)
private theorem p3443107463 : Nat.Prime 3443107463 :=
  certified_prime (a:=5) (f:=[(2, 1), (1721553731, 1)]) (.cons p2 (.cons p1721553731 .nil)) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p649643 : Nat.Prime 649643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p3443107901 : Nat.Prime 3443107901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (53, 1), (649643, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p649643 .nil)))) (by decide +kernel)
private theorem row14668 : Covered 14668 14669 :=
  one (certified_pair (j:=14668) (d:=219) p3443107463 p3443107901 (by decide +kernel))
private theorem p5999263 : Nat.Prime 5999263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (691, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p3443576963 : Nat.Prime 3443576963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (5999263, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p5999263 .nil)))) (by decide +kernel)
private theorem p75253 : Nat.Prime 75253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6271, 1)]) (.cons p2 (.cons p3 (.cons p6271 .nil))) (by decide +kernel)
private theorem p3443577281 : Nat.Prime 3443577281 :=
  certified_prime (a:=21) (f:=[(2, 6), (5, 1), (11, 1), (13, 1), (75253, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p75253 .nil))))) (by decide +kernel)
private theorem row14669 : Covered 14669 14670 :=
  one (certified_pair (j:=14669) (d:=159) p3443576963 p3443577281 (by decide +kernel))
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p574007671 : Nat.Prime 574007671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (103, 1), (3259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p103 (.cons p3259 .nil)))))) (by decide +kernel)
private theorem p3444046027 : Nat.Prime 3444046027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (574007671, 1)]) (.cons p2 (.cons p3 (.cons p574007671 .nil))) (by decide +kernel)
private theorem p35129 : Nat.Prime 35129 :=
  certified_prime (a:=3) (f:=[(2, 3), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p3444047161 : Nat.Prime 3444047161 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (43, 1), (35129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 (.cons p35129 .nil)))))) (by decide +kernel)
private theorem row14670 : Covered 14670 14671 :=
  one (certified_pair (j:=14670) (d:=567) p3444046027 p3444047161 (by decide +kernel))
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p29339 : Nat.Prime 29339 :=
  certified_prime (a:=2) (f:=[(2, 1), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p3444515957 : Nat.Prime 3444515957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (599, 1), (29339, 1)]) (.cons p2 (.cons p7 (.cons p599 (.cons p29339 .nil)))) (by decide +kernel)
private theorem p301463 : Nat.Prime 301463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p353 .nil)))) (by decide +kernel)
private theorem p3444516239 : Nat.Prime 3444516239 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (197, 1), (301463, 1)]) (.cons p2 (.cons p29 (.cons p197 (.cons p301463 .nil)))) (by decide +kernel)
private theorem row14671 : Covered 14671 14672 :=
  one (certified_pair (j:=14671) (d:=141) p3444515957 p3444516239 (by decide +kernel))
private theorem p10459 : Nat.Prime 10459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3444985421 : Nat.Prime 3444985421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (383, 1), (10459, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p383 (.cons p10459 .nil))))) (by decide +kernel)
private theorem p12113 : Nat.Prime 12113 :=
  certified_prime (a:=3) (f:=[(2, 4), (757, 1)]) (.cons p2 (.cons p757 .nil)) (by decide +kernel)
private theorem p17757659 : Nat.Prime 17757659 :=
  certified_prime (a:=2) (f:=[(2, 1), (733, 1), (12113, 1)]) (.cons p2 (.cons p733 (.cons p12113 .nil))) (by decide +kernel)
private theorem p3444985847 : Nat.Prime 3444985847 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (17757659, 1)]) (.cons p2 (.cons p97 (.cons p17757659 .nil))) (by decide +kernel)
private theorem row14672 : Covered 14672 14673 :=
  one (certified_pair (j:=14672) (d:=213) p3444985421 p3444985847 (by decide +kernel))
private theorem p17669 : Nat.Prime 17669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p631 .nil))) (by decide +kernel)
private theorem p114848501 : Nat.Prime 114848501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (13, 1), (17669, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17669 .nil)))) (by decide +kernel)
private theorem p3445455031 : Nat.Prime 3445455031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (114848501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p114848501 .nil)))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p94169 : Nat.Prime 94169 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (149, 1)]) (.cons p2 (.cons p79 (.cons p149 .nil))) (by decide +kernel)
private theorem p3445455373 : Nat.Prime 3445455373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3049, 1), (94169, 1)]) (.cons p2 (.cons p3 (.cons p3049 (.cons p94169 .nil)))) (by decide +kernel)
private theorem row14673 : Covered 14673 14674 :=
  one (certified_pair (j:=14673) (d:=171) p3445455031 p3445455373 (by decide +kernel))
private theorem p26479 : Nat.Prime 26479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1471, 1)]) (.cons p2 (.cons p3 (.cons p1471 .nil))) (by decide +kernel)
private theorem p3445924103 : Nat.Prime 3445924103 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2099, 1), (26479, 1)]) (.cons p2 (.cons p31 (.cons p2099 (.cons p26479 .nil)))) (by decide +kernel)
private theorem p3445925501 : Nat.Prime 3445925501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (17, 1), (19, 2), (1123, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p1123 .nil))))) (by decide +kernel)
private theorem row14674 : Covered 14674 14675 :=
  one (certified_pair (j:=14674) (d:=699) p3445924103 p3445925501 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p3446393987 : Nat.Prime 3446393987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (1567, 1), (9241, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1567 (.cons p9241 .nil))))) (by decide +kernel)
private theorem p168281 : Nat.Prime 168281 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p3446394881 : Nat.Prime 3446394881 :=
  certified_prime (a:=6) (f:=[(2, 12), (5, 1), (168281, 1)]) (.cons p2 (.cons p5 (.cons p168281 .nil))) (by decide +kernel)
private theorem row14675 : Covered 14675 14676 :=
  one (certified_pair (j:=14675) (d:=447) p3446393987 p3446394881 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p9011 : Nat.Prime 9011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p72089 : Nat.Prime 72089 :=
  certified_prime (a:=3) (f:=[(2, 3), (9011, 1)]) (.cons p2 (.cons p9011 .nil)) (by decide +kernel)
private theorem p3446863447 : Nat.Prime 3446863447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (613, 1), (72089, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p613 (.cons p72089 .nil))))) (by decide +kernel)
private theorem p15957707 : Nat.Prime 15957707 :=
  certified_prime (a:=2) (f:=[(2, 1), (1543, 1), (5171, 1)]) (.cons p2 (.cons p1543 (.cons p5171 .nil))) (by decide +kernel)
private theorem p95746243 : Nat.Prime 95746243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15957707, 1)]) (.cons p2 (.cons p3 (.cons p15957707 .nil))) (by decide +kernel)
private theorem p3446864749 : Nat.Prime 3446864749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (95746243, 1)]) (.cons p2 (.cons p3 (.cons p95746243 .nil))) (by decide +kernel)
private theorem row14676 : Covered 14676 14677 :=
  one (certified_pair (j:=14676) (d:=651) p3446863447 p3446864749 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p31339397 : Nat.Prime 31339397 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (389, 1), (1831, 1)]) (.cons p2 (.cons p11 (.cons p389 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p3447333671 : Nat.Prime 3447333671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (31339397, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31339397 .nil)))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p3899699 : Nat.Prime 3899699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (10427, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p10427 .nil)))) (by decide +kernel)
private theorem p3447333917 : Nat.Prime 3447333917 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (3899699, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p3899699 .nil)))) (by decide +kernel)
private theorem row14677 : Covered 14677 14678 :=
  one (certified_pair (j:=14677) (d:=123) p3447333671 p3447333917 (by decide +kernel))
private theorem p590377 : Nat.Prime 590377 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p2361509 : Nat.Prime 2361509 :=
  certified_prime (a:=2) (f:=[(2, 2), (590377, 1)]) (.cons p2 (.cons p590377 .nil)) (by decide +kernel)
private theorem p3447803141 : Nat.Prime 3447803141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (73, 1), (2361509, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2361509 .nil)))) (by decide +kernel)
private theorem p615679 : Nat.Prime 615679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (107, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p137 .nil))))) (by decide +kernel)
private theorem p2462717 : Nat.Prime 2462717 :=
  certified_prime (a:=2) (f:=[(2, 2), (615679, 1)]) (.cons p2 (.cons p615679 .nil)) (by decide +kernel)
private theorem p34478039 : Nat.Prime 34478039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2462717, 1)]) (.cons p2 (.cons p7 (.cons p2462717 .nil))) (by decide +kernel)
private theorem p1723901951 : Nat.Prime 1723901951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (34478039, 1)]) (.cons p2 (.cons p5 (.cons p34478039 .nil))) (by decide +kernel)
private theorem p3447803903 : Nat.Prime 3447803903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1723901951, 1)]) (.cons p2 (.cons p1723901951 .nil)) (by decide +kernel)
private theorem row14678 : Covered 14678 14679 :=
  one (certified_pair (j:=14678) (d:=381) p3447803141 p3447803903 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p114942433 : Nat.Prime 114942433 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (89, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p3448272991 : Nat.Prime 3448272991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (114942433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p114942433 .nil)))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p70327 : Nat.Prime 70327 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (3907, 1)]) (.cons p2 (.cons p3 (.cons p3907 .nil))) (by decide +kernel)
private theorem p31928459 : Nat.Prime 31928459 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (70327, 1)]) (.cons p2 (.cons p227 (.cons p70327 .nil))) (by decide +kernel)
private theorem p3448273573 : Nat.Prime 3448273573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (31928459, 1)]) (.cons p2 (.cons p3 (.cons p31928459 .nil))) (by decide +kernel)
private theorem row14679 : Covered 14679 14680 :=
  one (certified_pair (j:=14679) (d:=291) p3448272991 p3448273573 (by decide +kernel))
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p82529 : Nat.Prime 82529 :=
  certified_prime (a:=3) (f:=[(2, 5), (2579, 1)]) (.cons p2 (.cons p2579 .nil)) (by decide +kernel)
private theorem p165059 : Nat.Prime 165059 :=
  certified_prime (a:=2) (f:=[(2, 1), (82529, 1)]) (.cons p2 (.cons p82529 .nil)) (by decide +kernel)
private theorem p3448742747 : Nat.Prime 3448742747 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (337, 1), (165059, 1)]) (.cons p2 (.cons p31 (.cons p337 (.cons p165059 .nil)))) (by decide +kernel)
private theorem p32413 : Nat.Prime 32413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p17243717 : Nat.Prime 17243717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (32413, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p32413 .nil)))) (by decide +kernel)
private theorem p3448743401 : Nat.Prime 3448743401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (17243717, 1)]) (.cons p2 (.cons p5 (.cons p17243717 .nil))) (by decide +kernel)
private theorem row14680 : Covered 14680 14681 :=
  one (certified_pair (j:=14680) (d:=327) p3448742747 p3448743401 (by decide +kernel))
private theorem p30469 : Nat.Prime 30469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p2539 .nil))) (by decide +kernel)
private theorem p132662027 : Nat.Prime 132662027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (311, 1), (30469, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p30469 .nil)))) (by decide +kernel)
private theorem p3449212703 : Nat.Prime 3449212703 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (132662027, 1)]) (.cons p2 (.cons p13 (.cons p132662027 .nil))) (by decide +kernel)
private theorem p157931 : Nat.Prime 157931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (929, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p929 .nil)))) (by decide +kernel)
private theorem p66331021 : Nat.Prime 66331021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (157931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p157931 .nil))))) (by decide +kernel)
private theorem p3449213093 : Nat.Prime 3449213093 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (66331021, 1)]) (.cons p2 (.cons p13 (.cons p66331021 .nil))) (by decide +kernel)
private theorem row14681 : Covered 14681 14682 :=
  one (certified_pair (j:=14681) (d:=195) p3449212703 p3449213093 (by decide +kernel))
private theorem p9582451 : Nat.Prime 9582451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (193, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p331 .nil))))) (by decide +kernel)
private theorem p3449682361 : Nat.Prime 3449682361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (9582451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9582451 .nil)))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p3449683147 : Nat.Prime 3449683147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (419, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p419 (.cons p887 .nil))))))) (by decide +kernel)
private theorem row14682 : Covered 14682 14683 :=
  one (certified_pair (j:=14682) (d:=393) p3449682361 p3449683147 (by decide +kernel))
private theorem p31033 : Nat.Prime 31033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p124133 : Nat.Prime 124133 :=
  certified_prime (a:=2) (f:=[(2, 2), (31033, 1)]) (.cons p2 (.cons p31033 .nil)) (by decide +kernel)
private theorem p3450152603 : Nat.Prime 3450152603 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1069, 1), (124133, 1)]) (.cons p2 (.cons p13 (.cons p1069 (.cons p124133 .nil)))) (by decide +kernel)
private theorem p108769 : Nat.Prime 108769 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p3450152681 : Nat.Prime 3450152681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (61, 1), (108769, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 (.cons p108769 .nil))))) (by decide +kernel)
private theorem row14683 : Covered 14683 14684 :=
  one (certified_pair (j:=14683) (d:=39) p3450152603 p3450152681 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p43132781 : Nat.Prime 43132781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (73, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p73 (.cons p953 .nil))))) (by decide +kernel)
private theorem p86265563 : Nat.Prime 86265563 :=
  certified_prime (a:=2) (f:=[(2, 1), (43132781, 1)]) (.cons p2 (.cons p43132781 .nil)) (by decide +kernel)
private theorem p1725311261 : Nat.Prime 1725311261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (86265563, 1)]) (.cons p2 (.cons p5 (.cons p86265563 .nil))) (by decide +kernel)
private theorem p3450622523 : Nat.Prime 3450622523 :=
  certified_prime (a:=2) (f:=[(2, 1), (1725311261, 1)]) (.cons p2 (.cons p1725311261 .nil)) (by decide +kernel)
private theorem p1014889 : Nat.Prime 1014889 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 2), (863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p863 .nil)))) (by decide +kernel)
private theorem p3450622601 : Nat.Prime 3450622601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (1014889, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1014889 .nil)))) (by decide +kernel)
private theorem row14684 : Covered 14684 14685 :=
  one (certified_pair (j:=14684) (d:=39) p3450622523 p3450622601 (by decide +kernel))
private theorem p3451092457 : Nat.Prime 3451092457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (53, 2), (71, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p71 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p38345473 : Nat.Prime 38345473 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 2), (11, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p89 .nil))))) (by decide +kernel)
private theorem p3451092571 : Nat.Prime 3451092571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (38345473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38345473 .nil)))) (by decide +kernel)
private theorem row14685 : Covered 14685 14686 :=
  one (certified_pair (j:=14685) (d:=57) p3451092457 p3451092571 (by decide +kernel))
private theorem p13337 : Nat.Prime 13337 :=
  certified_prime (a:=3) (f:=[(2, 3), (1667, 1)]) (.cons p2 (.cons p1667 .nil)) (by decide +kernel)
private theorem p17791559 : Nat.Prime 17791559 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (29, 1), (13337, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p13337 .nil)))) (by decide +kernel)
private theorem p3451562447 : Nat.Prime 3451562447 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (17791559, 1)]) (.cons p2 (.cons p97 (.cons p17791559 .nil))) (by decide +kernel)
private theorem p170971 : Nat.Prime 170971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p139 .nil))))) (by decide +kernel)
private theorem p3451562549 : Nat.Prime 3451562549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (103, 1), (170971, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p170971 .nil)))) (by decide +kernel)
private theorem row14686 : Covered 14686 14687 :=
  one (certified_pair (j:=14686) (d:=51) p3451562447 p3451562549 (by decide +kernel))
private theorem p15607 : Nat.Prime 15607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p280927 : Nat.Prime 280927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (15607, 1)]) (.cons p2 (.cons p3 (.cons p15607 .nil))) (by decide +kernel)
private theorem p431503873 : Nat.Prime 431503873 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (280927, 1)]) (.cons p2 (.cons p3 (.cons p280927 .nil))) (by decide +kernel)
private theorem p1726015493 : Nat.Prime 1726015493 :=
  certified_prime (a:=2) (f:=[(2, 2), (431503873, 1)]) (.cons p2 (.cons p431503873 .nil)) (by decide +kernel)
private theorem p3452030987 : Nat.Prime 3452030987 :=
  certified_prime (a:=2) (f:=[(2, 1), (1726015493, 1)]) (.cons p2 (.cons p1726015493 .nil)) (by decide +kernel)
private theorem p3452034041 : Nat.Prime 3452034041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (13, 1), (719, 1), (1319, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p719 (.cons p1319 .nil)))))) (by decide +kernel)
private theorem row14687 : Covered 14687 14688 :=
  one (certified_pair (j:=14687) (d:=1527) p3452030987 p3452034041 (by decide +kernel))
private theorem p3452501557 : Nat.Prime 3452501557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (457, 1), (3331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p457 (.cons p3331 .nil))))) (by decide +kernel)
private theorem p87277 : Nat.Prime 87277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p3452503567 : Nat.Prime 3452503567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (347, 1), (87277, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p347 (.cons p87277 .nil))))) (by decide +kernel)
private theorem row14688 : Covered 14688 14689 :=
  one (certified_pair (j:=14688) (d:=1005) p3452501557 p3452503567 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p971027 : Nat.Prime 971027 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (43, 1), (1613, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p246640859 : Nat.Prime 246640859 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (971027, 1)]) (.cons p2 (.cons p127 (.cons p971027 .nil))) (by decide +kernel)
private theorem p3452972027 : Nat.Prime 3452972027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (246640859, 1)]) (.cons p2 (.cons p7 (.cons p246640859 .nil))) (by decide +kernel)
private theorem p3127693 : Nat.Prime 3127693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (3671, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p3671 .nil)))) (by decide +kernel)
private theorem p18766159 : Nat.Prime 18766159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3127693, 1)]) (.cons p2 (.cons p3 (.cons p3127693 .nil))) (by decide +kernel)
private theorem p3452973257 : Nat.Prime 3452973257 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (18766159, 1)]) (.cons p2 (.cons p23 (.cons p18766159 .nil))) (by decide +kernel)
private theorem row14689 : Covered 14689 14690 :=
  one (certified_pair (j:=14689) (d:=615) p3452972027 p3452973257 (by decide +kernel))
private theorem p431680331 : Nat.Prime 431680331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (67, 1), (109, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p67 (.cons p109 (.cons p257 .nil)))))) (by decide +kernel)
private theorem p3453442649 : Nat.Prime 3453442649 :=
  certified_prime (a:=3) (f:=[(2, 3), (431680331, 1)]) (.cons p2 (.cons p431680331 .nil)) (by decide +kernel)
private theorem p48593 : Nat.Prime 48593 :=
  certified_prime (a:=3) (f:=[(2, 4), (3037, 1)]) (.cons p2 (.cons p3037 .nil)) (by decide +kernel)
private theorem p97187 : Nat.Prime 97187 :=
  certified_prime (a:=2) (f:=[(2, 1), (48593, 1)]) (.cons p2 (.cons p48593 .nil)) (by decide +kernel)
private theorem p3453442859 : Nat.Prime 3453442859 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (163, 1), (97187, 1)]) (.cons p2 (.cons p109 (.cons p163 (.cons p97187 .nil)))) (by decide +kernel)
private theorem row14690 : Covered 14690 14691 :=
  one (certified_pair (j:=14690) (d:=105) p3453442649 p3453442859 (by decide +kernel))
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p18959 : Nat.Prime 18959 :=
  certified_prime (a:=13) (f:=[(2, 1), (9479, 1)]) (.cons p2 (.cons p9479 .nil)) (by decide +kernel)
private theorem p3453912703 : Nat.Prime 3453912703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (349, 1), (18959, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p349 (.cons p18959 .nil))))) (by decide +kernel)
private theorem p41118013 : Nat.Prime 41118013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (103, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 (.cons p853 .nil))))) (by decide +kernel)
private theorem p3453913093 : Nat.Prime 3453913093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41118013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41118013 .nil)))) (by decide +kernel)
private theorem row14691 : Covered 14691 14692 :=
  one (certified_pair (j:=14691) (d:=195) p3453912703 p3453913093 (by decide +kernel))
private theorem p11093 : Nat.Prime 11093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p47 (.cons p59 .nil))) (by decide +kernel)
private theorem p3454382387 : Nat.Prime 3454382387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (29, 1), (59, 1), (11093, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p59 (.cons p11093 .nil)))))) (by decide +kernel)
private theorem p315181 : Nat.Prime 315181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p103 .nil))))) (by decide +kernel)
private theorem p3454383761 : Nat.Prime 3454383761 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (137, 1), (315181, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p315181 .nil)))) (by decide +kernel)
private theorem row14692 : Covered 14692 14693 :=
  one (certified_pair (j:=14692) (d:=687) p3454382387 p3454383761 (by decide +kernel))
private theorem p3454853243 : Nat.Prime 3454853243 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (2687, 1), (3331, 1)]) (.cons p2 (.cons p193 (.cons p2687 (.cons p3331 .nil)))) (by decide +kernel)
private theorem p86371333 : Nat.Prime 86371333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (79, 1), (2939, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p79 (.cons p2939 .nil))))) (by decide +kernel)
private theorem p3454853321 : Nat.Prime 3454853321 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (86371333, 1)]) (.cons p2 (.cons p5 (.cons p86371333 .nil))) (by decide +kernel)
private theorem row14693 : Covered 14693 14694 :=
  one (certified_pair (j:=14693) (d:=39) p3454853243 p3454853321 (by decide +kernel))
private theorem p61487 : Nat.Prime 61487 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (433, 1)]) (.cons p2 (.cons p71 (.cons p433 .nil))) (by decide +kernel)
private theorem p3455323453 : Nat.Prime 3455323453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (223, 1), (61487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 (.cons p61487 .nil))))) (by decide +kernel)
private theorem p738317 : Nat.Prime 738317 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (1409, 1)]) (.cons p2 (.cons p131 (.cons p1409 .nil))) (by decide +kernel)
private theorem p115177453 : Nat.Prime 115177453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (738317, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p738317 .nil)))) (by decide +kernel)
private theorem p3455323591 : Nat.Prime 3455323591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (115177453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p115177453 .nil)))) (by decide +kernel)
private theorem row14694 : Covered 14694 14695 :=
  one (certified_pair (j:=14694) (d:=69) p3455323453 p3455323591 (by decide +kernel))
private theorem p151903 : Nat.Prime 151903 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3455793251 : Nat.Prime 3455793251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (13, 1), (151903, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p151903 .nil))))) (by decide +kernel)
private theorem p369841 : Nat.Prime 369841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p67 .nil))))) (by decide +kernel)
private theorem p107993573 : Nat.Prime 107993573 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (369841, 1)]) (.cons p2 (.cons p73 (.cons p369841 .nil))) (by decide +kernel)
private theorem p3455794337 : Nat.Prime 3455794337 :=
  certified_prime (a:=3) (f:=[(2, 5), (107993573, 1)]) (.cons p2 (.cons p107993573 .nil)) (by decide +kernel)
private theorem row14695 : Covered 14695 14696 :=
  one (certified_pair (j:=14695) (d:=543) p3455793251 p3455794337 (by decide +kernel))
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p14897689 : Nat.Prime 14897689 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (13, 2), (3673, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3673 .nil)))) (by decide +kernel)
private theorem p3456263849 : Nat.Prime 3456263849 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (14897689, 1)]) (.cons p2 (.cons p29 (.cons p14897689 .nil))) (by decide +kernel)
private theorem p33569 : Nat.Prime 33569 :=
  certified_prime (a:=3) (f:=[(2, 5), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p33233311 : Nat.Prime 33233311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (33569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p33569 .nil))))) (by decide +kernel)
private theorem p1728132173 : Nat.Prime 1728132173 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (33233311, 1)]) (.cons p2 (.cons p13 (.cons p33233311 .nil))) (by decide +kernel)
private theorem p3456264347 : Nat.Prime 3456264347 :=
  certified_prime (a:=2) (f:=[(2, 1), (1728132173, 1)]) (.cons p2 (.cons p1728132173 .nil)) (by decide +kernel)
private theorem row14696 : Covered 14696 14697 :=
  one (certified_pair (j:=14696) (d:=249) p3456263849 p3456264347 (by decide +kernel))
private theorem p260453 : Nat.Prime 260453 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (149, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p149 .nil)))) (by decide +kernel)
private theorem p3646343 : Nat.Prime 3646343 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (260453, 1)]) (.cons p2 (.cons p7 (.cons p260453 .nil))) (by decide +kernel)
private theorem p7292687 : Nat.Prime 7292687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3646343, 1)]) (.cons p2 (.cons p3646343 .nil)) (by decide +kernel)
private theorem p3456733639 : Nat.Prime 3456733639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (79, 1), (7292687, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p7292687 .nil)))) (by decide +kernel)
private theorem p3456735229 : Nat.Prime 3456735229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (31, 1), (137, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p137 (.cons p983 .nil)))))) (by decide +kernel)
private theorem row14697 : Covered 14697 14698 :=
  one (certified_pair (j:=14697) (d:=795) p3456733639 p3456735229 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30643 : Nat.Prime 30643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p5107 .nil))) (by decide +kernel)
private theorem p3457204547 : Nat.Prime 3457204547 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2969, 1), (30643, 1)]) (.cons p2 (.cons p19 (.cons p2969 (.cons p30643 .nil)))) (by decide +kernel)
private theorem p1500523 : Nat.Prime 1500523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (47, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p313 .nil))))) (by decide +kernel)
private theorem p54018829 : Nat.Prime 54018829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1500523, 1)]) (.cons p2 (.cons p3 (.cons p1500523 .nil))) (by decide +kernel)
private theorem p3457205057 : Nat.Prime 3457205057 :=
  certified_prime (a:=3) (f:=[(2, 6), (54018829, 1)]) (.cons p2 (.cons p54018829 .nil)) (by decide +kernel)
private theorem row14698 : Covered 14698 14699 :=
  one (certified_pair (j:=14698) (d:=255) p3457204547 p3457205057 (by decide +kernel))
private theorem p43220939 : Nat.Prime 43220939 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (139, 1), (1453, 1)]) (.cons p2 (.cons p107 (.cons p139 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p3457675121 : Nat.Prime 3457675121 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (43220939, 1)]) (.cons p2 (.cons p5 (.cons p43220939 .nil))) (by decide +kernel)
private theorem p43220941 : Nat.Prime 43220941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (61, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p1728837641 : Nat.Prime 1728837641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43220941, 1)]) (.cons p2 (.cons p5 (.cons p43220941 .nil))) (by decide +kernel)
private theorem p3457675283 : Nat.Prime 3457675283 :=
  certified_prime (a:=2) (f:=[(2, 1), (1728837641, 1)]) (.cons p2 (.cons p1728837641 .nil)) (by decide +kernel)
private theorem row14699 : Covered 14699 14700 :=
  one (certified_pair (j:=14699) (d:=81) p3457675121 p3457675283 (by decide +kernel))
private theorem p12529513 : Nat.Prime 12529513 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (19, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p71 .nil))))) (by decide +kernel)
private theorem p3458145589 : Nat.Prime 3458145589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (12529513, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p12529513 .nil)))) (by decide +kernel)
private theorem p153409 : Nat.Prime 153409 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3458145679 : Nat.Prime 3458145679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 2), (153409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p153409 .nil))))) (by decide +kernel)
private theorem row14700 : Covered 14700 14701 :=
  one (certified_pair (j:=14700) (d:=45) p3458145589 p3458145679 (by decide +kernel))
private theorem p94307 : Nat.Prime 94307 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (773, 1)]) (.cons p2 (.cons p61 (.cons p773 .nil))) (by decide +kernel)
private theorem p3458614919 : Nat.Prime 3458614919 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (1667, 1), (94307, 1)]) (.cons p2 (.cons p11 (.cons p1667 (.cons p94307 .nil)))) (by decide +kernel)
private theorem p864654319 : Nat.Prime 864654319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (19, 1), (23, 1), (3331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p23 (.cons p3331 .nil)))))) (by decide +kernel)
private theorem p3458617277 : Nat.Prime 3458617277 :=
  certified_prime (a:=2) (f:=[(2, 2), (864654319, 1)]) (.cons p2 (.cons p864654319 .nil)) (by decide +kernel)
private theorem row14701 : Covered 14701 14702 :=
  one (certified_pair (j:=14701) (d:=1179) p3458614919 p3458617277 (by decide +kernel))
private theorem p123538801 : Nat.Prime 123538801 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (7, 2), (11, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p3459086429 : Nat.Prime 3459086429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (123538801, 1)]) (.cons p2 (.cons p7 (.cons p123538801 .nil))) (by decide +kernel)
private theorem p864771689 : Nat.Prime 864771689 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (83, 1), (197, 1), (601, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p197 (.cons p601 .nil))))) (by decide +kernel)
private theorem p1729543379 : Nat.Prime 1729543379 :=
  certified_prime (a:=2) (f:=[(2, 1), (864771689, 1)]) (.cons p2 (.cons p864771689 .nil)) (by decide +kernel)
private theorem p3459086759 : Nat.Prime 3459086759 :=
  certified_prime (a:=7) (f:=[(2, 1), (1729543379, 1)]) (.cons p2 (.cons p1729543379 .nil)) (by decide +kernel)
private theorem row14702 : Covered 14702 14703 :=
  one (certified_pair (j:=14702) (d:=165) p3459086429 p3459086759 (by decide +kernel))
private theorem p52417531 : Nat.Prime 52417531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (11, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p3459557047 : Nat.Prime 3459557047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (52417531, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p52417531 .nil)))) (by decide +kernel)
private theorem p385939 : Nat.Prime 385939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p3459557197 : Nat.Prime 3459557197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (83, 1), (385939, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p385939 .nil)))) (by decide +kernel)
private theorem row14703 : Covered 14703 14704 :=
  one (certified_pair (j:=14703) (d:=75) p3459557047 p3459557197 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6779 : Nat.Prime 6779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3389, 1)]) (.cons p2 (.cons p3389 .nil)) (by decide +kernel)
private theorem p135581 : Nat.Prime 135581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6779, 1)]) (.cons p2 (.cons p5 (.cons p6779 .nil))) (by decide +kernel)
private theorem p39318491 : Nat.Prime 39318491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (135581, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p135581 .nil)))) (by decide +kernel)
private theorem p78636983 : Nat.Prime 78636983 :=
  certified_prime (a:=5) (f:=[(2, 1), (39318491, 1)]) (.cons p2 (.cons p39318491 .nil)) (by decide +kernel)
private theorem p3460027253 : Nat.Prime 3460027253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (78636983, 1)]) (.cons p2 (.cons p11 (.cons p78636983 .nil))) (by decide +kernel)
private theorem p3460028111 : Nat.Prime 3460028111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (31, 1), (43, 1), (3371, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p43 (.cons p3371 .nil))))))) (by decide +kernel)
private theorem row14704 : Covered 14704 14705 :=
  one (certified_pair (j:=14704) (d:=429) p3460027253 p3460028111 (by decide +kernel))
private theorem p35869 : Nat.Prime 35869 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1730248823 : Nat.Prime 1730248823 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (271, 1), (35869, 1)]) (.cons p2 (.cons p89 (.cons p271 (.cons p35869 .nil)))) (by decide +kernel)
private theorem p3460497647 : Nat.Prime 3460497647 :=
  certified_prime (a:=5) (f:=[(2, 1), (1730248823, 1)]) (.cons p2 (.cons p1730248823 .nil)) (by decide +kernel)
private theorem p30013 : Nat.Prime 30013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3460498901 : Nat.Prime 3460498901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (1153, 1), (30013, 1)]) (.cons p2 (.cons p5 (.cons p1153 (.cons p30013 .nil)))) (by decide +kernel)
private theorem row14705 : Covered 14705 14706 :=
  one (certified_pair (j:=14705) (d:=627) p3460497647 p3460498901 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p3460968523 : Nat.Prime 3460968523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (463, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p463 (.cons p1987 .nil)))))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3460969273 : Nat.Prime 3460969273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (1657, 1), (3001, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1657 (.cons p3001 .nil))))) (by decide +kernel)
private theorem row14706 : Covered 14706 14707 :=
  one (certified_pair (j:=14706) (d:=375) p3460968523 p3460969273 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p36997 : Nat.Prime 36997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p3083 .nil))) (by decide +kernel)
private theorem p173071967 : Nat.Prime 173071967 :=
  certified_prime (a:=5) (f:=[(2, 1), (2339, 1), (36997, 1)]) (.cons p2 (.cons p2339 (.cons p36997 .nil))) (by decide +kernel)
private theorem p3461439341 : Nat.Prime 3461439341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173071967, 1)]) (.cons p2 (.cons p5 (.cons p173071967 .nil))) (by decide +kernel)
private theorem p414643 : Nat.Prime 414643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p1730719883 : Nat.Prime 1730719883 :=
  certified_prime (a:=2) (f:=[(2, 1), (2087, 1), (414643, 1)]) (.cons p2 (.cons p2087 (.cons p414643 .nil))) (by decide +kernel)
private theorem p3461439767 : Nat.Prime 3461439767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1730719883, 1)]) (.cons p2 (.cons p1730719883 .nil)) (by decide +kernel)
private theorem row14707 : Covered 14707 14708 :=
  one (certified_pair (j:=14707) (d:=213) p3461439341 p3461439767 (by decide +kernel))
private theorem p29297 : Nat.Prime 29297 :=
  certified_prime (a:=3) (f:=[(2, 4), (1831, 1)]) (.cons p2 (.cons p1831 .nil)) (by decide +kernel)
private theorem p59083 : Nat.Prime 59083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p229 .nil)))) (by decide +kernel)
private theorem p3461909303 : Nat.Prime 3461909303 :=
  certified_prime (a:=5) (f:=[(2, 1), (29297, 1), (59083, 1)]) (.cons p2 (.cons p29297 (.cons p59083 .nil))) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p3461911181 : Nat.Prime 3461911181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (271, 1), (7019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p271 (.cons p7019 .nil)))))) (by decide +kernel)
private theorem row14708 : Covered 14708 14709 :=
  one (certified_pair (j:=14708) (d:=939) p3461909303 p3461911181 (by decide +kernel))
private theorem p186149 : Nat.Prime 186149 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (269, 1)]) (.cons p2 (.cons p173 (.cons p269 .nil))) (by decide +kernel)
private theorem p372299 : Nat.Prime 372299 :=
  certified_prime (a:=2) (f:=[(2, 1), (186149, 1)]) (.cons p2 (.cons p186149 .nil)) (by decide +kernel)
private theorem p23082539 : Nat.Prime 23082539 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (372299, 1)]) (.cons p2 (.cons p31 (.cons p372299 .nil))) (by decide +kernel)
private theorem p3462380851 : Nat.Prime 3462380851 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (23082539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23082539 .nil)))) (by decide +kernel)
private theorem p3462381073 : Nat.Prime 3462381073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (31, 1), (229, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p229 (.cons p1129 .nil))))) (by decide +kernel)
private theorem row14709 : Covered 14709 14710 :=
  one (certified_pair (j:=14709) (d:=111) p3462380851 p3462381073 (by decide +kernel))
private theorem p166739 : Nat.Prime 166739 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (13, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p333479 : Nat.Prime 333479 :=
  certified_prime (a:=11) (f:=[(2, 1), (166739, 1)]) (.cons p2 (.cons p166739 .nil)) (by decide +kernel)
private theorem p666959 : Nat.Prime 666959 :=
  certified_prime (a:=13) (f:=[(2, 1), (333479, 1)]) (.cons p2 (.cons p333479 .nil)) (by decide +kernel)
private theorem p3462851129 : Nat.Prime 3462851129 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (59, 1), (666959, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p666959 .nil)))) (by decide +kernel)
private theorem p197381 : Nat.Prime 197381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p139 .nil)))) (by decide +kernel)
private theorem p101848597 : Nat.Prime 101848597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (197381, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p197381 .nil)))) (by decide +kernel)
private theorem p3462852299 : Nat.Prime 3462852299 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (101848597, 1)]) (.cons p2 (.cons p17 (.cons p101848597 .nil))) (by decide +kernel)
private theorem row14710 : Covered 14710 14711 :=
  one (certified_pair (j:=14710) (d:=585) p3462851129 p3462852299 (by decide +kernel))
private theorem p164419 : Nat.Prime 164419 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (67, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p409 .nil)))) (by decide +kernel)
private theorem p3463321817 : Nat.Prime 3463321817 :=
  certified_prime (a:=3) (f:=[(2, 3), (2633, 1), (164419, 1)]) (.cons p2 (.cons p2633 (.cons p164419 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p1080263 : Nat.Prime 1080263 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (4253, 1)]) (.cons p2 (.cons p127 (.cons p4253 .nil))) (by decide +kernel)
private theorem p3463323179 : Nat.Prime 3463323179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (229, 1), (1080263, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p1080263 .nil)))) (by decide +kernel)
private theorem row14711 : Covered 14711 14712 :=
  one (certified_pair (j:=14711) (d:=681) p3463321817 p3463323179 (by decide +kernel))
private theorem p18121 : Nat.Prime 18121 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p3463792909 : Nat.Prime 3463792909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (937, 1), (18121, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p937 (.cons p18121 .nil))))) (by decide +kernel)
private theorem p3463793719 : Nat.Prime 3463793719 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (2551, 1), (2939, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2551 (.cons p2939 .nil)))))) (by decide +kernel)
private theorem row14712 : Covered 14712 14713 :=
  one (certified_pair (j:=14712) (d:=405) p3463792909 p3463793719 (by decide +kernel))
private theorem p1800553 : Nat.Prime 1800553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (29, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p199 .nil))))) (by decide +kernel)
private theorem p3464263973 : Nat.Prime 3464263973 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (37, 1), (1800553, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p1800553 .nil)))) (by decide +kernel)
private theorem p23003 : Nat.Prime 23003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p276037 : Nat.Prime 276037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23003, 1)]) (.cons p2 (.cons p3 (.cons p23003 .nil))) (by decide +kernel)
private theorem p3464264351 : Nat.Prime 3464264351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (251, 1), (276037, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p276037 .nil)))) (by decide +kernel)
private theorem row14713 : Covered 14713 14714 :=
  one (certified_pair (j:=14713) (d:=189) p3464263973 p3464264351 (by decide +kernel))
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p3464734937 : Nat.Prime 3464734937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (5737, 1), (5807, 1)]) (.cons p2 (.cons p13 (.cons p5737 (.cons p5807 .nil)))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p85103 : Nat.Prime 85103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (2503, 1)]) (.cons p2 (.cons p17 (.cons p2503 .nil))) (by decide +kernel)
private theorem p170207 : Nat.Prime 170207 :=
  certified_prime (a:=5) (f:=[(2, 1), (85103, 1)]) (.cons p2 (.cons p85103 .nil)) (by decide +kernel)
private theorem p2382899 : Nat.Prime 2382899 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (170207, 1)]) (.cons p2 (.cons p7 (.cons p170207 .nil))) (by decide +kernel)
private theorem p3464735147 : Nat.Prime 3464735147 :=
  certified_prime (a:=2) (f:=[(2, 1), (727, 1), (2382899, 1)]) (.cons p2 (.cons p727 (.cons p2382899 .nil))) (by decide +kernel)
private theorem row14714 : Covered 14714 14715 :=
  one (certified_pair (j:=14714) (d:=105) p3464734937 p3464735147 (by decide +kernel))
private theorem p36095893 : Nat.Prime 36095893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (613, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613 (.cons p701 .nil))))) (by decide +kernel)
private theorem p3465205729 : Nat.Prime 3465205729 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (36095893, 1)]) (.cons p2 (.cons p3 (.cons p36095893 .nil))) (by decide +kernel)
private theorem p2291803 : Nat.Prime 2291803 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (67, 1), (5701, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p5701 .nil)))) (by decide +kernel)
private theorem p82504909 : Nat.Prime 82504909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2291803, 1)]) (.cons p2 (.cons p3 (.cons p2291803 .nil))) (by decide +kernel)
private theorem p3465206179 : Nat.Prime 3465206179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (82504909, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p82504909 .nil)))) (by decide +kernel)
private theorem row14715 : Covered 14715 14716 :=
  one (certified_pair (j:=14715) (d:=225) p3465205729 p3465206179 (by decide +kernel))
private theorem p1201691 : Nat.Prime 1201691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17167 .nil)))) (by decide +kernel)
private theorem p247548347 : Nat.Prime 247548347 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (1201691, 1)]) (.cons p2 (.cons p103 (.cons p1201691 .nil))) (by decide +kernel)
private theorem p3465676859 : Nat.Prime 3465676859 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (247548347, 1)]) (.cons p2 (.cons p7 (.cons p247548347 .nil))) (by decide +kernel)
private theorem p136573 : Nat.Prime 136573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p599 .nil)))) (by decide +kernel)
private theorem p7101797 : Nat.Prime 7101797 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (136573, 1)]) (.cons p2 (.cons p13 (.cons p136573 .nil))) (by decide +kernel)
private theorem p3465676937 : Nat.Prime 3465676937 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (7101797, 1)]) (.cons p2 (.cons p61 (.cons p7101797 .nil))) (by decide +kernel)
private theorem row14716 : Covered 14716 14717 :=
  one (certified_pair (j:=14716) (d:=39) p3465676859 p3465676937 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p3466147787 : Nat.Prime 3466147787 :=
  certified_prime (a:=2) (f:=[(2, 1), (467, 1), (1637, 1), (2267, 1)]) (.cons p2 (.cons p467 (.cons p1637 (.cons p2267 .nil)))) (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p414611 : Nat.Prime 414611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (5923, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5923 .nil)))) (by decide +kernel)
private theorem p3466147961 : Nat.Prime 3466147961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (19, 1), (414611, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p414611 .nil))))) (by decide +kernel)
private theorem row14717 : Covered 14717 14718 :=
  one (certified_pair (j:=14717) (d:=87) p3466147787 p3466147961 (by decide +kernel))
private theorem p98327 : Nat.Prime 98327 :=
  certified_prime (a:=5) (f:=[(2, 1), (211, 1), (233, 1)]) (.cons p2 (.cons p211 (.cons p233 .nil))) (by decide +kernel)
private theorem p2556503 : Nat.Prime 2556503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (98327, 1)]) (.cons p2 (.cons p13 (.cons p98327 .nil))) (by decide +kernel)
private theorem p5113007 : Nat.Prime 5113007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2556503, 1)]) (.cons p2 (.cons p2556503 .nil)) (by decide +kernel)
private theorem p3466618747 : Nat.Prime 3466618747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (5113007, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p5113007 .nil)))) (by decide +kernel)
private theorem p3466619017 : Nat.Prime 3466619017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (1459, 1), (14143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1459 (.cons p14143 .nil))))) (by decide +kernel)
private theorem row14718 : Covered 14718 14719 :=
  one (certified_pair (j:=14718) (d:=135) p3466618747 p3466619017 (by decide +kernel))
private theorem p189169 : Nat.Prime 189169 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p563 .nil)))) (by decide +kernel)
private theorem p3467089433 : Nat.Prime 3467089433 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (79, 1), (189169, 1)]) (.cons p2 (.cons p29 (.cons p79 (.cons p189169 .nil)))) (by decide +kernel)
private theorem p16477 : Nat.Prime 16477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p1373 .nil))) (by decide +kernel)
private theorem p49529863 : Nat.Prime 49529863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (167, 1), (16477, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p16477 .nil)))) (by decide +kernel)
private theorem p3467090411 : Nat.Prime 3467090411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (49529863, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p49529863 .nil)))) (by decide +kernel)
private theorem row14719 : Covered 14719 14720 :=
  one (certified_pair (j:=14719) (d:=489) p3467089433 p3467090411 (by decide +kernel))
private theorem p916859 : Nat.Prime 916859 :=
  certified_prime (a:=2) (f:=[(2, 1), (449, 1), (1021, 1)]) (.cons p2 (.cons p449 (.cons p1021 .nil))) (by decide +kernel)
private theorem p3467560739 : Nat.Prime 3467560739 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (61, 1), (916859, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p916859 .nil)))) (by decide +kernel)
private theorem p66931 : Nat.Prime 66931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p97 .nil))))) (by decide +kernel)
private theorem p3467561249 : Nat.Prime 3467561249 :=
  certified_prime (a:=3) (f:=[(2, 5), (1619, 1), (66931, 1)]) (.cons p2 (.cons p1619 (.cons p66931 .nil))) (by decide +kernel)
private theorem row14720 : Covered 14720 14721 :=
  one (certified_pair (j:=14720) (d:=255) p3467560739 p3467561249 (by decide +kernel))
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p281131 : Nat.Prime 281131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (9371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9371 .nil)))) (by decide +kernel)
private theorem p3468032017 : Nat.Prime 3468032017 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (257, 1), (281131, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p281131 .nil)))) (by decide +kernel)
private theorem p44461951 : Nat.Prime 44461951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (151, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p151 .nil))))) (by decide +kernel)
private theorem p3468032179 : Nat.Prime 3468032179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (44461951, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p44461951 .nil)))) (by decide +kernel)
private theorem row14721 : Covered 14721 14722 :=
  one (certified_pair (j:=14721) (d:=81) p3468032017 p3468032179 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p162917 : Nat.Prime 162917 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (241, 1)]) (.cons p2 (.cons p13 (.cons p241 .nil))) (by decide +kernel)
private theorem p3468502931 : Nat.Prime 3468502931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2129, 1), (162917, 1)]) (.cons p2 (.cons p5 (.cons p2129 (.cons p162917 .nil)))) (by decide +kernel)
private theorem p2408683 : Nat.Prime 2408683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (109, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p109 (.cons p127 .nil))))) (by decide +kernel)
private theorem p216781471 : Nat.Prime 216781471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2408683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2408683 .nil)))) (by decide +kernel)
private theorem p3468503537 : Nat.Prime 3468503537 :=
  certified_prime (a:=3) (f:=[(2, 4), (216781471, 1)]) (.cons p2 (.cons p216781471 .nil)) (by decide +kernel)
private theorem row14722 : Covered 14722 14723 :=
  one (certified_pair (j:=14722) (d:=303) p3468502931 p3468503537 (by decide +kernel))
private theorem p6151 : Nat.Prime 6151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p61511 : Nat.Prime 61511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6151, 1)]) (.cons p2 (.cons p5 (.cons p6151 .nil))) (by decide +kernel)
private theorem p3468974357 : Nat.Prime 3468974357 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (613, 1), (61511, 1)]) (.cons p2 (.cons p23 (.cons p613 (.cons p61511 .nil)))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3468974447 : Nat.Prime 3468974447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (67, 1), (547, 1), (6761, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p547 (.cons p6761 .nil))))) (by decide +kernel)
private theorem row14723 : Covered 14723 14724 :=
  one (certified_pair (j:=14723) (d:=45) p3468974357 p3468974447 (by decide +kernel))
private theorem p23459 : Nat.Prime 23459 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (317, 1)]) (.cons p2 (.cons p37 (.cons p317 .nil))) (by decide +kernel)
private theorem p3469445347 : Nat.Prime 3469445347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (157, 2), (23459, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p23459 .nil)))) (by decide +kernel)
private theorem p18061 : Nat.Prime 18061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p3469445857 : Nat.Prime 3469445857 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (23, 1), (29, 1), (18061, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p18061 .nil))))) (by decide +kernel)
private theorem row14724 : Covered 14724 14725 :=
  one (certified_pair (j:=14724) (d:=255) p3469445347 p3469445857 (by decide +kernel))
private theorem p7289741 : Nat.Prime 7289741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (9851, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p9851 .nil)))) (by decide +kernel)
private theorem p3469916717 : Nat.Prime 3469916717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (7289741, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p7289741 .nil)))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p3469916951 : Nat.Prime 3469916951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (4799, 1), (14461, 1)]) (.cons p2 (.cons p5 (.cons p4799 (.cons p14461 .nil)))) (by decide +kernel)
private theorem row14725 : Covered 14725 14726 :=
  one (certified_pair (j:=14725) (d:=117) p3469916717 p3469916951 (by decide +kernel))
private theorem p17053 : Nat.Prime 17053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3470387819 : Nat.Prime 3470387819 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (1049, 1), (17053, 1)]) (.cons p2 (.cons p97 (.cons p1049 (.cons p17053 .nil)))) (by decide +kernel)
private theorem p595877 : Nat.Prime 595877 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (479, 1)]) (.cons p2 (.cons p311 (.cons p479 .nil))) (by decide +kernel)
private theorem p4767017 : Nat.Prime 4767017 :=
  certified_prime (a:=3) (f:=[(2, 3), (595877, 1)]) (.cons p2 (.cons p595877 .nil)) (by decide +kernel)
private theorem p3470388377 : Nat.Prime 3470388377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (4767017, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4767017 .nil)))) (by decide +kernel)
private theorem row14726 : Covered 14726 14727 :=
  one (certified_pair (j:=14726) (d:=279) p3470387819 p3470388377 (by decide +kernel))
private theorem p238547 : Nat.Prime 238547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1549, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p3470858851 : Nat.Prime 3470858851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (97, 1), (238547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p238547 .nil))))) (by decide +kernel)
private theorem p4017199 : Nat.Prime 4017199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (409, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p1637 .nil)))) (by decide +kernel)
private theorem p3470859937 : Nat.Prime 3470859937 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (4017199, 1)]) (.cons p2 (.cons p3 (.cons p4017199 .nil))) (by decide +kernel)
private theorem row14727 : Covered 14727 14728 :=
  one (certified_pair (j:=14727) (d:=543) p3470858851 p3470859937 (by decide +kernel))
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p404113 : Nat.Prime 404113 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (8419, 1)]) (.cons p2 (.cons p3 (.cons p8419 .nil))) (by decide +kernel)
private theorem p3471330671 : Nat.Prime 3471330671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (859, 1), (404113, 1)]) (.cons p2 (.cons p5 (.cons p859 (.cons p404113 .nil)))) (by decide +kernel)
private theorem p307633 : Nat.Prime 307633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p3471330773 : Nat.Prime 3471330773 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (31, 1), (307633, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p307633 .nil))))) (by decide +kernel)
private theorem row14728 : Covered 14728 14729 :=
  one (certified_pair (j:=14728) (d:=51) p3471330671 p3471330773 (by decide +kernel))
private theorem p347180203 : Nat.Prime 347180203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (71, 1), (83, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p83 (.cons p1091 .nil))))) (by decide +kernel)
private theorem p3471802031 : Nat.Prime 3471802031 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (347180203, 1)]) (.cons p2 (.cons p5 (.cons p347180203 .nil))) (by decide +kernel)
private theorem p33247 : Nat.Prime 33247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p199483 : Nat.Prime 199483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (33247, 1)]) (.cons p2 (.cons p3 (.cons p33247 .nil))) (by decide +kernel)
private theorem p3471802133 : Nat.Prime 3471802133 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (229, 1), (199483, 1)]) (.cons p2 (.cons p19 (.cons p229 (.cons p199483 .nil)))) (by decide +kernel)
private theorem row14729 : Covered 14729 14730 :=
  one (certified_pair (j:=14729) (d:=51) p3471802031 p3471802133 (by decide +kernel))
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p3472273279 : Nat.Prime 3472273279 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (6689, 1), (9613, 1)]) (.cons p2 (.cons p3 (.cons p6689 (.cons p9613 .nil)))) (by decide +kernel)
private theorem p3472273669 : Nat.Prime 3472273669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 2), (277, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p277 (.cons p1087 .nil))))) (by decide +kernel)
private theorem row14730 : Covered 14730 14731 :=
  one (certified_pair (j:=14730) (d:=195) p3472273279 p3472273669 (by decide +kernel))
private theorem p6637 : Nat.Prime 6637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6836111 : Nat.Prime 6836111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (103, 1), (6637, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p6637 .nil)))) (by decide +kernel)
private theorem p13672223 : Nat.Prime 13672223 :=
  certified_prime (a:=5) (f:=[(2, 1), (6836111, 1)]) (.cons p2 (.cons p6836111 .nil)) (by decide +kernel)
private theorem p3472744643 : Nat.Prime 3472744643 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (13672223, 1)]) (.cons p2 (.cons p127 (.cons p13672223 .nil))) (by decide +kernel)
private theorem p9043607 : Nat.Prime 9043607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (103, 1), (307, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p103 (.cons p307 .nil))))) (by decide +kernel)
private theorem p54261643 : Nat.Prime 54261643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9043607, 1)]) (.cons p2 (.cons p3 (.cons p9043607 .nil))) (by decide +kernel)
private theorem p3472745153 : Nat.Prime 3472745153 :=
  certified_prime (a:=3) (f:=[(2, 6), (54261643, 1)]) (.cons p2 (.cons p54261643 .nil)) (by decide +kernel)
private theorem row14731 : Covered 14731 14732 :=
  one (certified_pair (j:=14731) (d:=255) p3472744643 p3472745153 (by decide +kernel))
private theorem p307691 : Nat.Prime 307691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p3473216009 : Nat.Prime 3473216009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (83, 1), (307691, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p307691 .nil)))) (by decide +kernel)
private theorem p1228153 : Nat.Prime 1228153 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (73, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p701 .nil)))) (by decide +kernel)
private theorem p248086907 : Nat.Prime 248086907 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1228153, 1)]) (.cons p2 (.cons p101 (.cons p1228153 .nil))) (by decide +kernel)
private theorem p3473216699 : Nat.Prime 3473216699 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (248086907, 1)]) (.cons p2 (.cons p7 (.cons p248086907 .nil))) (by decide +kernel)
private theorem row14732 : Covered 14732 14733 :=
  one (certified_pair (j:=14732) (d:=345) p3473216009 p3473216699 (by decide +kernel))
private theorem p82706851 : Nat.Prime 82706851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (23, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p61 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p3473687743 : Nat.Prime 3473687743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (82706851, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p82706851 .nil)))) (by decide +kernel)
private theorem p742241 : Nat.Prime 742241 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (4639, 1)]) (.cons p2 (.cons p5 (.cons p4639 .nil))) (by decide +kernel)
private theorem p57894799 : Nat.Prime 57894799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (742241, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p742241 .nil)))) (by decide +kernel)
private theorem p3473687941 : Nat.Prime 3473687941 :=
  certified_prime (a:=21) (f:=[(2, 2), (3, 1), (5, 1), (57894799, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p57894799 .nil)))) (by decide +kernel)
private theorem row14733 : Covered 14733 14734 :=
  one (certified_pair (j:=14733) (d:=99) p3473687743 p3473687941 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p24611 : Nat.Prime 24611 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p49223 : Nat.Prime 49223 :=
  certified_prime (a:=5) (f:=[(2, 1), (24611, 1)]) (.cons p2 (.cons p24611 .nil)) (by decide +kernel)
private theorem p3474159341 : Nat.Prime 3474159341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (3529, 1), (49223, 1)]) (.cons p2 (.cons p5 (.cons p3529 (.cons p49223 .nil)))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p720481 : Nat.Prime 720481 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p79 .nil))))) (by decide +kernel)
private theorem p3474159383 : Nat.Prime 3474159383 :=
  certified_prime (a:=5) (f:=[(2, 1), (2411, 1), (720481, 1)]) (.cons p2 (.cons p2411 (.cons p720481 .nil))) (by decide +kernel)
private theorem row14734 : Covered 14734 14735 :=
  one (certified_pair (j:=14734) (d:=21) p3474159341 p3474159383 (by decide +kernel))
private theorem p14741 : Nat.Prime 14741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p29483 : Nat.Prime 29483 :=
  certified_prime (a:=2) (f:=[(2, 1), (14741, 1)]) (.cons p2 (.cons p14741 .nil)) (by decide +kernel)
private theorem p10790779 : Nat.Prime 10790779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (29483, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p29483 .nil)))) (by decide +kernel)
private theorem p3474630839 : Nat.Prime 3474630839 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (23, 1), (10790779, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p10790779 .nil)))) (by decide +kernel)
private theorem p12965041 : Nat.Prime 12965041 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1637 .nil))))) (by decide +kernel)
private theorem p3474630989 : Nat.Prime 3474630989 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (12965041, 1)]) (.cons p2 (.cons p67 (.cons p12965041 .nil))) (by decide +kernel)
private theorem row14735 : Covered 14735 14736 :=
  one (certified_pair (j:=14735) (d:=75) p3474630839 p3474630989 (by decide +kernel))
private theorem p362897 : Nat.Prime 362897 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (613, 1)]) (.cons p2 (.cons p37 (.cons p613 .nil))) (by decide +kernel)
private theorem p3475101673 : Nat.Prime 3475101673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (19, 1), (362897, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p362897 .nil))))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p132749 : Nat.Prime 132749 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (11, 1), (431, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p431 .nil)))) (by decide +kernel)
private theorem p3475103323 : Nat.Prime 3475103323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4363, 1), (132749, 1)]) (.cons p2 (.cons p3 (.cons p4363 (.cons p132749 .nil)))) (by decide +kernel)
private theorem row14736 : Covered 14736 14737 :=
  one (certified_pair (j:=14736) (d:=825) p3475101673 p3475103323 (by decide +kernel))
private theorem p3475573847 : Nat.Prime 3475573847 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (227, 1), (277, 1), (953, 1)]) (.cons p2 (.cons p29 (.cons p227 (.cons p277 (.cons p953 .nil))))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p1472701 : Nat.Prime 1472701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (4909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4909 .nil)))) (by decide +kernel)
private theorem p173778719 : Nat.Prime 173778719 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (1472701, 1)]) (.cons p2 (.cons p59 (.cons p1472701 .nil))) (by decide +kernel)
private theorem p3475574381 : Nat.Prime 3475574381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173778719, 1)]) (.cons p2 (.cons p5 (.cons p173778719 .nil))) (by decide +kernel)
private theorem row14737 : Covered 14737 14738 :=
  one (certified_pair (j:=14737) (d:=267) p3475573847 p3475574381 (by decide +kernel))
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p68909 : Nat.Prime 68909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3476045597 : Nat.Prime 3476045597 :=
  certified_prime (a:=2) (f:=[(2, 2), (12611, 1), (68909, 1)]) (.cons p2 (.cons p12611 (.cons p68909 .nil))) (by decide +kernel)
private theorem p35837 : Nat.Prime 35837 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p12686299 : Nat.Prime 12686299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (35837, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p35837 .nil)))) (by decide +kernel)
private theorem p3476045927 : Nat.Prime 3476045927 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (12686299, 1)]) (.cons p2 (.cons p137 (.cons p12686299 .nil))) (by decide +kernel)
private theorem row14738 : Covered 14738 14739 :=
  one (certified_pair (j:=14738) (d:=165) p3476045597 p3476045927 (by decide +kernel))
private theorem p20063 : Nat.Prime 20063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1433, 1)]) (.cons p2 (.cons p7 (.cons p1433 .nil))) (by decide +kernel)
private theorem p579419441 : Nat.Prime 579419441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (19, 2), (20063, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p20063 .nil)))) (by decide +kernel)
private theorem p3476516647 : Nat.Prime 3476516647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (579419441, 1)]) (.cons p2 (.cons p3 (.cons p579419441 .nil))) (by decide +kernel)
private theorem p1270657 : Nat.Prime 1270657 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p5082629 : Nat.Prime 5082629 :=
  certified_prime (a:=2) (f:=[(2, 2), (1270657, 1)]) (.cons p2 (.cons p1270657 .nil)) (by decide +kernel)
private theorem p3476518237 : Nat.Prime 3476518237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (5082629, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5082629 .nil)))) (by decide +kernel)
private theorem row14739 : Covered 14739 14740 :=
  one (certified_pair (j:=14739) (d:=795) p3476516647 p3476518237 (by decide +kernel))
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1738494503 : Nat.Prime 1738494503 :=
  certified_prime (a:=5) (f:=[(2, 1), (181, 1), (491, 1), (9781, 1)]) (.cons p2 (.cons p181 (.cons p491 (.cons p9781 .nil)))) (by decide +kernel)
private theorem p3476989007 : Nat.Prime 3476989007 :=
  certified_prime (a:=5) (f:=[(2, 1), (1738494503, 1)]) (.cons p2 (.cons p1738494503 .nil)) (by decide +kernel)
private theorem p24677 : Nat.Prime 24677 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (199, 1)]) (.cons p2 (.cons p31 (.cons p199 .nil))) (by decide +kernel)
private theorem p3476989301 : Nat.Prime 3476989301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (1409, 1), (24677, 1)]) (.cons p2 (.cons p5 (.cons p1409 (.cons p24677 .nil)))) (by decide +kernel)
private theorem row14740 : Covered 14740 14741 :=
  one (certified_pair (j:=14740) (d:=147) p3476989007 p3476989301 (by decide +kernel))
private theorem p20217793 : Nat.Prime 20217793 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 3), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p3477460397 : Nat.Prime 3477460397 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (20217793, 1)]) (.cons p2 (.cons p43 (.cons p20217793 .nil))) (by decide +kernel)
private theorem p167009 : Nat.Prime 167009 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (307, 1)]) (.cons p2 (.cons p17 (.cons p307 .nil))) (by decide +kernel)
private theorem p3477461399 : Nat.Prime 3477461399 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (359, 1), (167009, 1)]) (.cons p2 (.cons p29 (.cons p359 (.cons p167009 .nil)))) (by decide +kernel)
private theorem row14741 : Covered 14741 14742 :=
  one (certified_pair (j:=14741) (d:=501) p3477460397 p3477461399 (by decide +kernel))
private theorem p22153 : Nat.Prime 22153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3477932389 : Nat.Prime 3477932389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 2), (89, 1), (22153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p22153 .nil))))) (by decide +kernel)
private theorem p11147221 : Nat.Prime 11147221 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 4), (5, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p983 .nil))))) (by decide +kernel)
private theorem p579655493 : Nat.Prime 579655493 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (11147221, 1)]) (.cons p2 (.cons p13 (.cons p11147221 .nil))) (by decide +kernel)
private theorem p3477932959 : Nat.Prime 3477932959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (579655493, 1)]) (.cons p2 (.cons p3 (.cons p579655493 .nil))) (by decide +kernel)
private theorem row14742 : Covered 14742 14743 :=
  one (certified_pair (j:=14742) (d:=285) p3477932389 p3477932959 (by decide +kernel))
private theorem p8269 : Nat.Prime 8269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1739202233 : Nat.Prime 1739202233 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (431, 1), (8269, 1)]) (.cons p2 (.cons p61 (.cons p431 (.cons p8269 .nil)))) (by decide +kernel)
private theorem p3478404467 : Nat.Prime 3478404467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1739202233, 1)]) (.cons p2 (.cons p1739202233 .nil)) (by decide +kernel)
private theorem p14747 : Nat.Prime 14747 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (101, 1)]) (.cons p2 (.cons p73 (.cons p101 .nil))) (by decide +kernel)
private theorem p31057183 : Nat.Prime 31057183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (13, 1), (14747, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p14747 .nil)))) (by decide +kernel)
private theorem p3478404497 : Nat.Prime 3478404497 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31057183, 1)]) (.cons p2 (.cons p7 (.cons p31057183 .nil))) (by decide +kernel)
private theorem row14743 : Covered 14743 14744 :=
  one (certified_pair (j:=14743) (d:=15) p3478404467 p3478404497 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p10067 : Nat.Prime 10067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p80537 : Nat.Prime 80537 :=
  certified_prime (a:=3) (f:=[(2, 3), (10067, 1)]) (.cons p2 (.cons p10067 .nil)) (by decide +kernel)
private theorem p3478876253 : Nat.Prime 3478876253 :=
  certified_prime (a:=2) (f:=[(2, 2), (10799, 1), (80537, 1)]) (.cons p2 (.cons p10799 (.cons p80537 .nil))) (by decide +kernel)
private theorem p400331 : Nat.Prime 400331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p43 .nil))))) (by decide +kernel)
private theorem p3478876391 : Nat.Prime 3478876391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (79, 1), (400331, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p400331 .nil))))) (by decide +kernel)
private theorem row14744 : Covered 14744 14745 :=
  one (certified_pair (j:=14744) (d:=69) p3478876253 p3478876391 (by decide +kernel))
private theorem p14869009 : Nat.Prime 14869009 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 4), (7, 1), (11, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p149 .nil))))) (by decide +kernel)
private theorem p3479348107 : Nat.Prime 3479348107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (14869009, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p14869009 .nil)))) (by decide +kernel)
private theorem p3479348281 : Nat.Prime 3479348281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (607, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p607 (.cons p1291 .nil)))))) (by decide +kernel)
private theorem row14745 : Covered 14745 14746 :=
  one (certified_pair (j:=14745) (d:=87) p3479348107 p3479348281 (by decide +kernel))
private theorem p3479819309 : Nat.Prime 3479819309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (149, 1), (859, 1), (971, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p859 (.cons p971 .nil))))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p3479820887 : Nat.Prime 3479820887 :=
  certified_prime (a:=5) (f:=[(2, 1), (337, 1), (1171, 1), (4409, 1)]) (.cons p2 (.cons p337 (.cons p1171 (.cons p4409 .nil)))) (by decide +kernel)
private theorem row14746 : Covered 14746 14747 :=
  one (certified_pair (j:=14746) (d:=789) p3479819309 p3479820887 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p24799 : Nat.Prime 24799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p4133 .nil))) (by decide +kernel)
private theorem p348029167 : Nat.Prime 348029167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2339, 1), (24799, 1)]) (.cons p2 (.cons p3 (.cons p2339 (.cons p24799 .nil)))) (by decide +kernel)
private theorem p3480291671 : Nat.Prime 3480291671 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (348029167, 1)]) (.cons p2 (.cons p5 (.cons p348029167 .nil))) (by decide +kernel)
private theorem p363439 : Nat.Prime 363439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (61, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p331 .nil)))) (by decide +kernel)
private theorem p6541903 : Nat.Prime 6541903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (363439, 1)]) (.cons p2 (.cons p3 (.cons p363439 .nil))) (by decide +kernel)
private theorem p3480292397 : Nat.Prime 3480292397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (6541903, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p6541903 .nil)))) (by decide +kernel)
private theorem row14747 : Covered 14747 14748 :=
  one (certified_pair (j:=14747) (d:=363) p3480291671 p3480292397 (by decide +kernel))
private theorem p8363 : Nat.Prime 8363 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p37 (.cons p113 .nil))) (by decide +kernel)
private theorem p217439 : Nat.Prime 217439 :=
  certified_prime (a:=29) (f:=[(2, 1), (13, 1), (8363, 1)]) (.cons p2 (.cons p13 (.cons p8363 .nil))) (by decide +kernel)
private theorem p3480763513 : Nat.Prime 3480763513 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (29, 1), (217439, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p217439 .nil))))) (by decide +kernel)
private theorem p3480764491 : Nat.Prime 3480764491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (79, 1), (97, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p97 (.cons p103 .nil))))))) (by decide +kernel)
private theorem row14748 : Covered 14748 14749 :=
  one (certified_pair (j:=14748) (d:=489) p3480763513 p3480764491 (by decide +kernel))
private theorem p479509 : Nat.Prime 479509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p158237971 : Nat.Prime 158237971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (479509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p479509 .nil))))) (by decide +kernel)
private theorem p3481235363 : Nat.Prime 3481235363 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (158237971, 1)]) (.cons p2 (.cons p11 (.cons p158237971 .nil))) (by decide +kernel)
private theorem p19069 : Nat.Prime 19069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3481236641 : Nat.Prime 3481236641 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (163, 1), (19069, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p163 (.cons p19069 .nil))))) (by decide +kernel)
private theorem row14749 : Covered 14749 14750 :=
  one (certified_pair (j:=14749) (d:=639) p3481235363 p3481236641 (by decide +kernel))
private theorem p24229 : Nat.Prime 24229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (673, 1)]) (.cons p2 (.cons p3 (.cons p673 .nil))) (by decide +kernel)
private theorem p348170731 : Nat.Prime 348170731 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (5, 1), (479, 1), (24229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p479 (.cons p24229 .nil))))) (by decide +kernel)
private theorem p3481707311 : Nat.Prime 3481707311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (348170731, 1)]) (.cons p2 (.cons p5 (.cons p348170731 .nil))) (by decide +kernel)
private theorem p20681 : Nat.Prime 20681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p165449 : Nat.Prime 165449 :=
  certified_prime (a:=3) (f:=[(2, 3), (20681, 1)]) (.cons p2 (.cons p20681 .nil)) (by decide +kernel)
private theorem p3481708757 : Nat.Prime 3481708757 :=
  certified_prime (a:=2) (f:=[(2, 2), (5261, 1), (165449, 1)]) (.cons p2 (.cons p5261 (.cons p165449 .nil))) (by decide +kernel)
private theorem row14750 : Covered 14750 14751 :=
  one (certified_pair (j:=14750) (d:=723) p3481707311 p3481708757 (by decide +kernel))
private theorem p55697 : Nat.Prime 55697 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 2)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p1113941 : Nat.Prime 1113941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (55697, 1)]) (.cons p2 (.cons p5 (.cons p55697 .nil))) (by decide +kernel)
private theorem p3482179567 : Nat.Prime 3482179567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (521, 1), (1113941, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p1113941 .nil)))) (by decide +kernel)
private theorem p13807 : Nat.Prime 13807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p21017 : Nat.Prime 21017 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (71, 1)]) (.cons p2 (.cons p37 (.cons p71 .nil))) (by decide +kernel)
private theorem p3482180629 : Nat.Prime 3482180629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13807, 1), (21017, 1)]) (.cons p2 (.cons p3 (.cons p13807 (.cons p21017 .nil)))) (by decide +kernel)
private theorem row14751 : Covered 14751 14752 :=
  one (certified_pair (j:=14751) (d:=531) p3482179567 p3482180629 (by decide +kernel))
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p3482652167 : Nat.Prime 3482652167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (29, 1), (127, 1), (9649, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p127 (.cons p9649 .nil))))) (by decide +kernel)
private theorem p280859 : Nat.Prime 280859 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p5617181 : Nat.Prime 5617181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (280859, 1)]) (.cons p2 (.cons p5 (.cons p280859 .nil))) (by decide +kernel)
private theorem p3482652221 : Nat.Prime 3482652221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (5617181, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p5617181 .nil)))) (by decide +kernel)
private theorem row14752 : Covered 14752 14753 :=
  one (certified_pair (j:=14752) (d:=27) p3482652167 p3482652221 (by decide +kernel))
private theorem p11399 : Nat.Prime 11399 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p41 (.cons p139 .nil))) (by decide +kernel)
private theorem p3483124037 : Nat.Prime 3483124037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (1559, 1), (11399, 1)]) (.cons p2 (.cons p7 (.cons p1559 (.cons p11399 .nil)))) (by decide +kernel)
private theorem p1054853 : Nat.Prime 1054853 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (859, 1)]) (.cons p2 (.cons p307 (.cons p859 .nil))) (by decide +kernel)
private theorem p3483124607 : Nat.Prime 3483124607 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (127, 1), (1054853, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p1054853 .nil)))) (by decide +kernel)
private theorem row14753 : Covered 14753 14754 :=
  one (certified_pair (j:=14753) (d:=285) p3483124037 p3483124607 (by decide +kernel))
private theorem p58013 : Nat.Prime 58013 :=
  certified_prime (a:=2) (f:=[(2, 2), (14503, 1)]) (.cons p2 (.cons p14503 .nil)) (by decide +kernel)
private theorem p116027 : Nat.Prime 116027 :=
  certified_prime (a:=2) (f:=[(2, 1), (58013, 1)]) (.cons p2 (.cons p58013 .nil)) (by decide +kernel)
private theorem p2088487 : Nat.Prime 2088487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (116027, 1)]) (.cons p2 (.cons p3 (.cons p116027 .nil))) (by decide +kernel)
private theorem p3483596317 : Nat.Prime 3483596317 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (139, 1), (2088487, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p2088487 .nil)))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p3483596647 : Nat.Prime 3483596647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (73, 1), (107, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p107 (.cons p2753 .nil))))) (by decide +kernel)
private theorem row14754 : Covered 14754 14755 :=
  one (certified_pair (j:=14754) (d:=165) p3483596317 p3483596647 (by decide +kernel))
private theorem p167021 : Nat.Prime 167021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p334043 : Nat.Prime 334043 :=
  certified_prime (a:=2) (f:=[(2, 1), (167021, 1)]) (.cons p2 (.cons p167021 .nil)) (by decide +kernel)
private theorem p3484068491 : Nat.Prime 3484068491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (149, 1), (334043, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p149 (.cons p334043 .nil))))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p1288487 : Nat.Prime 1288487 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1), (3373, 1)]) (.cons p2 (.cons p191 (.cons p3373 .nil))) (by decide +kernel)
private theorem p435508607 : Nat.Prime 435508607 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (1288487, 1)]) (.cons p2 (.cons p13 (.cons p1288487 .nil))) (by decide +kernel)
private theorem p3484068857 : Nat.Prime 3484068857 :=
  certified_prime (a:=3) (f:=[(2, 3), (435508607, 1)]) (.cons p2 (.cons p435508607 .nil)) (by decide +kernel)
private theorem row14755 : Covered 14755 14756 :=
  one (certified_pair (j:=14755) (d:=183) p3484068491 p3484068857 (by decide +kernel))
private theorem p12451 : Nat.Prime 12451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p871571 : Nat.Prime 871571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (12451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p12451 .nil)))) (by decide +kernel)
private theorem p3484540859 : Nat.Prime 3484540859 :=
  certified_prime (a:=2) (f:=[(2, 1), (1999, 1), (871571, 1)]) (.cons p2 (.cons p1999 (.cons p871571 .nil))) (by decide +kernel)
private theorem p15019573 : Nat.Prime 15019573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (509, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p3484540937 : Nat.Prime 3484540937 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (15019573, 1)]) (.cons p2 (.cons p29 (.cons p15019573 .nil))) (by decide +kernel)
private theorem row14756 : Covered 14756 14757 :=
  one (certified_pair (j:=14756) (d:=39) p3484540859 p3484540937 (by decide +kernel))
private theorem p3485013151 : Nat.Prime 3485013151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (149, 1), (211, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p211 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p9839 : Nat.Prime 9839 :=
  certified_prime (a:=7) (f:=[(2, 1), (4919, 1)]) (.cons p2 (.cons p4919 .nil)) (by decide +kernel)
private theorem p3485013157 : Nat.Prime 3485013157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (9839, 2)]) (.cons p2 (.cons p3 (.cons p9839 .nil))) (by decide +kernel)
private theorem row14757 : Covered 14757 14758 :=
  one (certified_pair (j:=14757) (d:=3) p3485013151 p3485013157 (by decide +kernel))
private theorem p34211 : Nat.Prime 34211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p311 .nil)))) (by decide +kernel)
private theorem p3485485103 : Nat.Prime 3485485103 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (421, 1), (34211, 1)]) (.cons p2 (.cons p11 (.cons p421 (.cons p34211 .nil)))) (by decide +kernel)
private theorem p3485485781 : Nat.Prime 3485485781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (23, 2), (2477, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p2477 .nil)))))) (by decide +kernel)
private theorem row14758 : Covered 14758 14759 :=
  one (certified_pair (j:=14758) (d:=339) p3485485103 p3485485781 (by decide +kernel))
private theorem p3485957603 : Nat.Prime 3485957603 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (137, 1), (353, 1), (1567, 1)]) (.cons p2 (.cons p23 (.cons p137 (.cons p353 (.cons p1567 .nil))))) (by decide +kernel)
private theorem p21787237 : Nat.Prime 21787237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (41, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p509 .nil))))) (by decide +kernel)
private theorem p3485957921 : Nat.Prime 3485957921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (21787237, 1)]) (.cons p2 (.cons p5 (.cons p21787237 .nil))) (by decide +kernel)
private theorem row14759 : Covered 14759 14760 :=
  one (certified_pair (j:=14759) (d:=159) p3485957603 p3485957921 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p12953 : Nat.Prime 12953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1619, 1)]) (.cons p2 (.cons p1619 .nil)) (by decide +kernel)
private theorem p3486429481 : Nat.Prime 3486429481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (2243, 1), (12953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2243 (.cons p12953 .nil))))) (by decide +kernel)
private theorem p26573 : Nat.Prime 26573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3486430747 : Nat.Prime 3486430747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (197, 1), (26573, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p197 (.cons p26573 .nil))))) (by decide +kernel)
private theorem row14760 : Covered 14760 14761 :=
  one (certified_pair (j:=14760) (d:=633) p3486429481 p3486430747 (by decide +kernel))
private theorem p10601 : Nat.Prime 10601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p14951 : Nat.Prime 14951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3486902123 : Nat.Prime 3486902123 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (10601, 1), (14951, 1)]) (.cons p2 (.cons p11 (.cons p10601 (.cons p14951 .nil)))) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2886509 : Nat.Prime 2886509 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (3739, 1)]) (.cons p2 (.cons p193 (.cons p3739 .nil))) (by decide +kernel)
private theorem p3486902873 : Nat.Prime 3486902873 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 1), (2886509, 1)]) (.cons p2 (.cons p151 (.cons p2886509 .nil))) (by decide +kernel)
private theorem row14761 : Covered 14761 14762 :=
  one (certified_pair (j:=14761) (d:=375) p3486902123 p3486902873 (by decide +kernel))
private theorem p17851 : Nat.Prime 17851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1071061 : Nat.Prime 1071061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17851 .nil)))) (by decide +kernel)
private theorem p3487374617 : Nat.Prime 3487374617 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (1071061, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1071061 .nil)))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p401309 : Nat.Prime 401309 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (2447, 1)]) (.cons p2 (.cons p41 (.cons p2447 .nil))) (by decide +kernel)
private theorem p3487375211 : Nat.Prime 3487375211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (79, 1), (401309, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p401309 .nil))))) (by decide +kernel)
private theorem row14762 : Covered 14762 14763 :=
  one (certified_pair (j:=14762) (d:=297) p3487374617 p3487375211 (by decide +kernel))
private theorem p378949 : Nat.Prime 378949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p3487846597 : Nat.Prime 3487846597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (59, 1), (378949, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p378949 .nil))))) (by decide +kernel)
private theorem p624391 : Nat.Prime 624391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p3487848127 : Nat.Prime 3487848127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (19, 1), (624391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p624391 .nil))))) (by decide +kernel)
private theorem row14763 : Covered 14763 14764 :=
  one (certified_pair (j:=14763) (d:=765) p3487846597 p3487848127 (by decide +kernel))
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p11177 : Nat.Prime 11177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p127 .nil))) (by decide +kernel)
private theorem p3488319347 : Nat.Prime 3488319347 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (5381, 1), (11177, 1)]) (.cons p2 (.cons p29 (.cons p5381 (.cons p11177 .nil)))) (by decide +kernel)
private theorem p5892433 : Nat.Prime 5892433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p3488320337 : Nat.Prime 3488320337 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (5892433, 1)]) (.cons p2 (.cons p37 (.cons p5892433 .nil))) (by decide +kernel)
private theorem row14764 : Covered 14764 14765 :=
  one (certified_pair (j:=14764) (d:=495) p3488319347 p3488320337 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p31489 : Nat.Prime 31489 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p3488792267 : Nat.Prime 3488792267 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1787, 1), (31489, 1)]) (.cons p2 (.cons p31 (.cons p1787 (.cons p31489 .nil)))) (by decide +kernel)
private theorem p12459973 : Nat.Prime 12459973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (37, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p3488792441 : Nat.Prime 3488792441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (12459973, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p12459973 .nil)))) (by decide +kernel)
private theorem row14765 : Covered 14765 14766 :=
  one (certified_pair (j:=14765) (d:=87) p3488792267 p3488792441 (by decide +kernel))
private theorem p453269 : Nat.Prime 453269 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (2411, 1)]) (.cons p2 (.cons p47 (.cons p2411 .nil))) (by decide +kernel)
private theorem p3489264763 : Nat.Prime 3489264763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1283, 1), (453269, 1)]) (.cons p2 (.cons p3 (.cons p1283 (.cons p453269 .nil)))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p347813 : Nat.Prime 347813 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (977, 1)]) (.cons p2 (.cons p89 (.cons p977 .nil))) (by decide +kernel)
private theorem p695627 : Nat.Prime 695627 :=
  certified_prime (a:=2) (f:=[(2, 1), (347813, 1)]) (.cons p2 (.cons p347813 .nil)) (by decide +kernel)
private theorem p3489265033 : Nat.Prime 3489265033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (695627, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p695627 .nil))))) (by decide +kernel)
private theorem row14766 : Covered 14766 14767 :=
  one (certified_pair (j:=14766) (d:=135) p3489264763 p3489265033 (by decide +kernel))
private theorem p19181 : Nat.Prime 19181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p153449 : Nat.Prime 153449 :=
  certified_prime (a:=3) (f:=[(2, 3), (19181, 1)]) (.cons p2 (.cons p19181 .nil)) (by decide +kernel)
private theorem p3489737159 : Nat.Prime 3489737159 :=
  certified_prime (a:=17) (f:=[(2, 1), (83, 1), (137, 1), (153449, 1)]) (.cons p2 (.cons p83 (.cons p137 (.cons p153449 .nil)))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p3489737789 : Nat.Prime 3489737789 :=
  certified_prime (a:=2) (f:=[(2, 2), (401, 1), (751, 1), (2897, 1)]) (.cons p2 (.cons p401 (.cons p751 (.cons p2897 .nil)))) (by decide +kernel)
private theorem row14767 : Covered 14767 14768 :=
  one (certified_pair (j:=14767) (d:=315) p3489737159 p3489737789 (by decide +kernel))
private theorem p436276079 : Nat.Prime 436276079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (79, 1), (433, 1), (911, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p433 (.cons p911 .nil))))) (by decide +kernel)
private theorem p3490208633 : Nat.Prime 3490208633 :=
  certified_prime (a:=3) (f:=[(2, 3), (436276079, 1)]) (.cons p2 (.cons p436276079 .nil)) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p3490211531 : Nat.Prime 3490211531 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (43, 1), (563, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p563 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem row14768 : Covered 14768 14769 :=
  one (certified_pair (j:=14768) (d:=1449) p3490208633 p3490211531 (by decide +kernel))
private theorem p14149 : Nat.Prime 14149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p311279 : Nat.Prime 311279 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (14149, 1)]) (.cons p2 (.cons p11 (.cons p14149 .nil))) (by decide +kernel)
private theorem p3490682707 : Nat.Prime 3490682707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (89, 1), (311279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p311279 .nil))))) (by decide +kernel)
private theorem p24379 : Nat.Prime 24379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p239 .nil)))) (by decide +kernel)
private theorem p3490682737 : Nat.Prime 3490682737 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 1), (19, 1), (157, 1), (24379, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p157 (.cons p24379 .nil))))) (by decide +kernel)
private theorem row14769 : Covered 14769 14770 :=
  one (certified_pair (j:=14769) (d:=15) p3490682707 p3490682737 (by decide +kernel))
private theorem p23588881 : Nat.Prime 23588881 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (19, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p3491154389 : Nat.Prime 3491154389 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (23588881, 1)]) (.cons p2 (.cons p37 (.cons p23588881 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p17489 : Nat.Prime 17489 :=
  certified_prime (a:=3) (f:=[(2, 4), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p1574011 : Nat.Prime 1574011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17489 .nil)))) (by decide +kernel)
private theorem p3491156399 : Nat.Prime 3491156399 :=
  certified_prime (a:=11) (f:=[(2, 1), (1109, 1), (1574011, 1)]) (.cons p2 (.cons p1109 (.cons p1574011 .nil))) (by decide +kernel)
private theorem row14770 : Covered 14770 14771 :=
  one (certified_pair (j:=14770) (d:=1005) p3491154389 p3491156399 (by decide +kernel))
private theorem p34361 : Nat.Prime 34361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (859, 1)]) (.cons p2 (.cons p5 (.cons p859 .nil))) (by decide +kernel)
private theorem p11957629 : Nat.Prime 11957629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (34361, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p34361 .nil)))) (by decide +kernel)
private theorem p3491627669 : Nat.Prime 3491627669 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (11957629, 1)]) (.cons p2 (.cons p73 (.cons p11957629 .nil))) (by decide +kernel)
private theorem p16703 : Nat.Prime 16703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p3491628527 : Nat.Prime 3491628527 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (823, 1), (16703, 1)]) (.cons p2 (.cons p127 (.cons p823 (.cons p16703 .nil)))) (by decide +kernel)
private theorem row14771 : Covered 14771 14772 :=
  one (certified_pair (j:=14771) (d:=429) p3491627669 p3491628527 (by decide +kernel))
private theorem p85691 : Nat.Prime 85691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p171383 : Nat.Prime 171383 :=
  certified_prime (a:=5) (f:=[(2, 1), (85691, 1)]) (.cons p2 (.cons p85691 .nil)) (by decide +kernel)
private theorem p3492100009 : Nat.Prime 3492100009 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (283, 1), (171383, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p171383 .nil)))) (by decide +kernel)
private theorem p134851 : Nat.Prime 134851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p31 .nil))))) (by decide +kernel)
private theorem p22385267 : Nat.Prime 22385267 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (134851, 1)]) (.cons p2 (.cons p83 (.cons p134851 .nil))) (by decide +kernel)
private theorem p582016943 : Nat.Prime 582016943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (22385267, 1)]) (.cons p2 (.cons p13 (.cons p22385267 .nil))) (by decide +kernel)
private theorem p3492101659 : Nat.Prime 3492101659 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (582016943, 1)]) (.cons p2 (.cons p3 (.cons p582016943 .nil))) (by decide +kernel)
private theorem row14772 : Covered 14772 14773 :=
  one (certified_pair (j:=14772) (d:=825) p3492100009 p3492101659 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p3492573473 : Nat.Prime 3492573473 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (659, 1), (5711, 1)]) (.cons p2 (.cons p29 (.cons p659 (.cons p5711 .nil)))) (by decide +kernel)
private theorem p18381967 : Nat.Prime 18381967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (311, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p9851 .nil)))) (by decide +kernel)
private theorem p3492573731 : Nat.Prime 3492573731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (18381967, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p18381967 .nil)))) (by decide +kernel)
private theorem row14773 : Covered 14773 14774 :=
  one (certified_pair (j:=14773) (d:=129) p3492573473 p3492573731 (by decide +kernel))
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p91331 : Nat.Prime 91331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9133, 1)]) (.cons p2 (.cons p5 (.cons p9133 .nil))) (by decide +kernel)
private theorem p3493045427 : Nat.Prime 3493045427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1471, 1), (91331, 1)]) (.cons p2 (.cons p13 (.cons p1471 (.cons p91331 .nil)))) (by decide +kernel)
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3493047377 : Nat.Prime 3493047377 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (397, 1), (6043, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p397 (.cons p6043 .nil))))) (by decide +kernel)
private theorem row14774 : Covered 14774 14775 :=
  one (certified_pair (j:=14774) (d:=975) p3493045427 p3493047377 (by decide +kernel))
private theorem p95891 : Nat.Prime 95891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p223 .nil)))) (by decide +kernel)
private theorem p191783 : Nat.Prime 191783 :=
  certified_prime (a:=5) (f:=[(2, 1), (95891, 1)]) (.cons p2 (.cons p95891 .nil)) (by decide +kernel)
private theorem p3493519129 : Nat.Prime 3493519129 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 2), (11, 1), (23, 1), (191783, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p191783 .nil))))) (by decide +kernel)
private theorem p2611001 : Nat.Prime 2611001 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 3), (7, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p3493519339 : Nat.Prime 3493519339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (223, 1), (2611001, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p2611001 .nil)))) (by decide +kernel)
private theorem row14775 : Covered 14775 14776 :=
  one (certified_pair (j:=14775) (d:=105) p3493519129 p3493519339 (by decide +kernel))
private theorem p7799089 : Nat.Prime 7799089 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (11, 1), (14771, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14771 .nil)))) (by decide +kernel)
private theorem p3493991873 : Nat.Prime 3493991873 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (7799089, 1)]) (.cons p2 (.cons p7 (.cons p7799089 .nil))) (by decide +kernel)
private theorem p37201 : Nat.Prime 37201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3493992323 : Nat.Prime 3493992323 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (311, 1), (37201, 1)]) (.cons p2 (.cons p151 (.cons p311 (.cons p37201 .nil)))) (by decide +kernel)
private theorem row14776 : Covered 14776 14777 :=
  one (certified_pair (j:=14776) (d:=225) p3493991873 p3493992323 (by decide +kernel))
private theorem p27883 : Nat.Prime 27883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1549, 1)]) (.cons p2 (.cons p3 (.cons p1549 .nil))) (by decide +kernel)
private theorem p3494464859 : Nat.Prime 3494464859 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (281, 1), (27883, 1)]) (.cons p2 (.cons p223 (.cons p281 (.cons p27883 .nil)))) (by decide +kernel)
private theorem p5672833 : Nat.Prime 5672833 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 1), (11, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p79 .nil))))) (by decide +kernel)
private theorem p3494465129 : Nat.Prime 3494465129 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (5672833, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5672833 .nil)))) (by decide +kernel)
private theorem row14777 : Covered 14777 14778 :=
  one (certified_pair (j:=14777) (d:=135) p3494464859 p3494465129 (by decide +kernel))
private theorem p3494937217 : Nat.Prime 3494937217 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1), (23, 1), (59, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p59 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p203953 : Nat.Prime 203953 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p607 .nil)))) (by decide +kernel)
private theorem p194163257 : Nat.Prime 194163257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (203953, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p203953 .nil)))) (by decide +kernel)
private theorem p3494938627 : Nat.Prime 3494938627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (194163257, 1)]) (.cons p2 (.cons p3 (.cons p194163257 .nil))) (by decide +kernel)
private theorem row14778 : Covered 14778 14779 :=
  one (certified_pair (j:=14778) (d:=705) p3494937217 p3494938627 (by decide +kernel))
private theorem p20051 : Nat.Prime 20051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (401, 1)]) (.cons p2 (.cons p5 (.cons p401 .nil))) (by decide +kernel)
private theorem p3495410627 : Nat.Prime 3495410627 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (863, 1), (20051, 1)]) (.cons p2 (.cons p101 (.cons p863 (.cons p20051 .nil)))) (by decide +kernel)
private theorem p19457 : Nat.Prime 19457 :=
  certified_prime (a:=3) (f:=[(2, 10), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p3495411137 : Nat.Prime 3495411137 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (401, 1), (19457, 1)]) (.cons p2 (.cons p7 (.cons p401 (.cons p19457 .nil)))) (by decide +kernel)
private theorem row14779 : Covered 14779 14780 :=
  one (certified_pair (j:=14779) (d:=255) p3495410627 p3495411137 (by decide +kernel))
private theorem p14783 : Nat.Prime 14783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p3495883841 : Nat.Prime 3495883841 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (739, 1), (14783, 1)]) (.cons p2 (.cons p5 (.cons p739 (.cons p14783 .nil)))) (by decide +kernel)
private theorem p2221019 : Nat.Prime 2221019 :=
  certified_prime (a:=6) (f:=[(2, 1), (23, 1), (53, 1), (911, 1)]) (.cons p2 (.cons p23 (.cons p53 (.cons p911 .nil)))) (by decide +kernel)
private theorem p3495883907 : Nat.Prime 3495883907 :=
  certified_prime (a:=2) (f:=[(2, 1), (787, 1), (2221019, 1)]) (.cons p2 (.cons p787 (.cons p2221019 .nil))) (by decide +kernel)
private theorem row14780 : Covered 14780 14781 :=
  one (certified_pair (j:=14780) (d:=33) p3495883841 p3495883907 (by decide +kernel))
private theorem p89293 : Nat.Prime 89293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p3496356709 : Nat.Prime 3496356709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (251, 1), (89293, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 (.cons p89293 .nil))))) (by decide +kernel)
private theorem p3496357087 : Nat.Prime 3496357087 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (71, 1), (487, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p487 (.cons p887 .nil)))))) (by decide +kernel)
private theorem row14781 : Covered 14781 14782 :=
  one (certified_pair (j:=14781) (d:=189) p3496356709 p3496357087 (by decide +kernel))
private theorem p8647 : Nat.Prime 8647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3496829507 : Nat.Prime 3496829507 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (839, 1), (8647, 1)]) (.cons p2 (.cons p241 (.cons p839 (.cons p8647 .nil)))) (by decide +kernel)
private theorem p13009 : Nat.Prime 13009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p312217 : Nat.Prime 312217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13009, 1)]) (.cons p2 (.cons p3 (.cons p13009 .nil))) (by decide +kernel)
private theorem p3496830401 : Nat.Prime 3496830401 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (7, 1), (312217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p312217 .nil)))) (by decide +kernel)
private theorem row14782 : Covered 14782 14783 :=
  one (certified_pair (j:=14782) (d:=447) p3496829507 p3496830401 (by decide +kernel))
private theorem p176989 : Nat.Prime 176989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 3), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1748651321 : Nat.Prime 1748651321 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (13, 1), (19, 1), (176989, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p176989 .nil))))) (by decide +kernel)
private theorem p3497302643 : Nat.Prime 3497302643 :=
  certified_prime (a:=2) (f:=[(2, 1), (1748651321, 1)]) (.cons p2 (.cons p1748651321 .nil)) (by decide +kernel)
private theorem p9931 : Nat.Prime 9931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p1410203 : Nat.Prime 1410203 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (9931, 1)]) (.cons p2 (.cons p71 (.cons p9931 .nil))) (by decide +kernel)
private theorem p3497303441 : Nat.Prime 3497303441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (1410203, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1410203 .nil)))) (by decide +kernel)
private theorem row14783 : Covered 14783 14784 :=
  one (certified_pair (j:=14783) (d:=399) p3497302643 p3497303441 (by decide +kernel))
private theorem p3497775403 : Nat.Prime 3497775403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (79, 1), (15601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p79 (.cons p15601 .nil)))))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p3497776921 : Nat.Prime 3497776921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (337, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p337 (.cons p2621 .nil)))))) (by decide +kernel)
private theorem row14784 : Covered 14784 14785 :=
  one (certified_pair (j:=14784) (d:=759) p3497775403 p3497776921 (by decide +kernel))
private theorem p21683 : Nat.Prime 21683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p293 .nil))) (by decide +kernel)
private theorem p3498248489 : Nat.Prime 3498248489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (67, 1), (21683, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p67 (.cons p21683 .nil))))) (by decide +kernel)
private theorem p15271 : Nat.Prime 15271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 .nil)))) (by decide +kernel)
private theorem p3498250139 : Nat.Prime 3498250139 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (2437, 1), (15271, 1)]) (.cons p2 (.cons p47 (.cons p2437 (.cons p15271 .nil)))) (by decide +kernel)
private theorem row14785 : Covered 14785 14786 :=
  one (certified_pair (j:=14785) (d:=825) p3498248489 p3498250139 (by decide +kernel))
private theorem p178853 : Nat.Prime 178853 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (733, 1)]) (.cons p2 (.cons p61 (.cons p733 .nil))) (by decide +kernel)
private theorem p3498722387 : Nat.Prime 3498722387 :=
  certified_prime (a:=2) (f:=[(2, 1), (9781, 1), (178853, 1)]) (.cons p2 (.cons p9781 (.cons p178853 .nil))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p36445027 : Nat.Prime 36445027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (53, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p3697 .nil))))) (by decide +kernel)
private theorem p218670163 : Nat.Prime 218670163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (36445027, 1)]) (.cons p2 (.cons p3 (.cons p36445027 .nil))) (by decide +kernel)
private theorem p3498722609 : Nat.Prime 3498722609 :=
  certified_prime (a:=3) (f:=[(2, 4), (218670163, 1)]) (.cons p2 (.cons p218670163 .nil)) (by decide +kernel)
private theorem row14786 : Covered 14786 14787 :=
  one (certified_pair (j:=14786) (d:=111) p3498722387 p3498722609 (by decide +kernel))
private theorem p3499195621 : Nat.Prime 3499195621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (1301, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1301 (.cons p1949 .nil)))))) (by decide +kernel)
private theorem p12409 : Nat.Prime 12409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p521179 : Nat.Prime 521179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (12409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12409 .nil)))) (by decide +kernel)
private theorem p3499195807 : Nat.Prime 3499195807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (373, 1), (521179, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p521179 .nil)))) (by decide +kernel)
private theorem row14787 : Covered 14787 14788 :=
  one (certified_pair (j:=14787) (d:=93) p3499195621 p3499195807 (by decide +kernel))
private theorem p14153 : Nat.Prime 14153 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p123637 : Nat.Prime 123637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10303, 1)]) (.cons p2 (.cons p3 (.cons p10303 .nil))) (by decide +kernel)
private theorem p3499668923 : Nat.Prime 3499668923 :=
  certified_prime (a:=2) (f:=[(2, 1), (14153, 1), (123637, 1)]) (.cons p2 (.cons p14153 (.cons p123637 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p18133 : Nat.Prime 18133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p3499669001 : Nat.Prime 3499669001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (193, 1), (18133, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p18133 .nil)))) (by decide +kernel)
private theorem row14788 : Covered 14788 14789 :=
  one (certified_pair (j:=14788) (d:=39) p3499668923 p3499669001 (by decide +kernel))
private theorem p237137 : Nat.Prime 237137 :=
  certified_prime (a:=3) (f:=[(2, 4), (14821, 1)]) (.cons p2 (.cons p14821 .nil)) (by decide +kernel)
private theorem p350014213 : Nat.Prime 350014213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (237137, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p237137 .nil)))) (by decide +kernel)
private theorem p3500142131 : Nat.Prime 3500142131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (350014213, 1)]) (.cons p2 (.cons p5 (.cons p350014213 .nil))) (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p246073 : Nat.Prime 246073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (10253, 1)]) (.cons p2 (.cons p3 (.cons p10253 .nil))) (by decide +kernel)
private theorem p3500142353 : Nat.Prime 3500142353 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (127, 1), (246073, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p246073 .nil)))) (by decide +kernel)
private theorem row14789 : Covered 14789 14790 :=
  one (certified_pair (j:=14789) (d:=111) p3500142131 p3500142353 (by decide +kernel))
private theorem p50857 : Nat.Prime 50857 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p203429 : Nat.Prime 203429 :=
  certified_prime (a:=2) (f:=[(2, 2), (50857, 1)]) (.cons p2 (.cons p50857 .nil)) (by decide +kernel)
private theorem p406859 : Nat.Prime 406859 :=
  certified_prime (a:=2) (f:=[(2, 1), (203429, 1)]) (.cons p2 (.cons p203429 .nil)) (by decide +kernel)
private theorem p3500614837 : Nat.Prime 3500614837 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (239, 1), (406859, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p406859 .nil)))) (by decide +kernel)
private theorem p48823 : Nat.Prime 48823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (79, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p103 .nil)))) (by decide +kernel)
private theorem p488231 : Nat.Prime 488231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (48823, 1)]) (.cons p2 (.cons p5 (.cons p48823 .nil))) (by decide +kernel)
private theorem p3500616271 : Nat.Prime 3500616271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (239, 1), (488231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p488231 .nil))))) (by decide +kernel)
private theorem row14790 : Covered 14790 14791 :=
  one (certified_pair (j:=14790) (d:=717) p3500614837 p3500616271 (by decide +kernel))
private theorem p46751 : Nat.Prime 46751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3501088889 : Nat.Prime 3501088889 :=
  certified_prime (a:=15) (f:=[(2, 3), (11, 1), (23, 1), (37, 1), (46751, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p37 (.cons p46751 .nil))))) (by decide +kernel)
private theorem p122347 : Nat.Prime 122347 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p971 .nil)))) (by decide +kernel)
private theorem p489389 : Nat.Prime 489389 :=
  certified_prime (a:=2) (f:=[(2, 2), (122347, 1)]) (.cons p2 (.cons p122347 .nil)) (by decide +kernel)
private theorem p3501088907 : Nat.Prime 3501088907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (73, 1), (489389, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p489389 .nil)))) (by decide +kernel)
private theorem row14791 : Covered 14791 14792 :=
  one (certified_pair (j:=14791) (d:=9) p3501088889 p3501088907 (by decide +kernel))
private theorem p236209 : Nat.Prime 236209 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p3501562217 : Nat.Prime 3501562217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (109, 1), (236209, 1)]) (.cons p2 (.cons p17 (.cons p109 (.cons p236209 .nil)))) (by decide +kernel)
private theorem p259183 : Nat.Prime 259183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p3501562331 : Nat.Prime 3501562331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (193, 1), (259183, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p193 (.cons p259183 .nil))))) (by decide +kernel)
private theorem row14792 : Covered 14792 14793 :=
  one (certified_pair (j:=14792) (d:=57) p3501562217 p3501562331 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p583672477 : Nat.Prime 583672477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (631, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p631 (.cons p4057 .nil))))) (by decide +kernel)
private theorem p3502034863 : Nat.Prime 3502034863 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (583672477, 1)]) (.cons p2 (.cons p3 (.cons p583672477 .nil))) (by decide +kernel)
private theorem p2334691 : Nat.Prime 2334691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (8647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8647 .nil)))) (by decide +kernel)
private theorem p3502036501 : Nat.Prime 3502036501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (2334691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2334691 .nil)))) (by decide +kernel)
private theorem row14793 : Covered 14793 14794 :=
  one (certified_pair (j:=14793) (d:=819) p3502034863 p3502036501 (by decide +kernel))
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p59729 : Nat.Prime 59729 :=
  certified_prime (a:=3) (f:=[(2, 4), (3733, 1)]) (.cons p2 (.cons p3733 .nil)) (by decide +kernel)
private theorem p3502508561 : Nat.Prime 3502508561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (733, 1), (59729, 1)]) (.cons p2 (.cons p5 (.cons p733 (.cons p59729 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p913063 : Nat.Prime 913063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (3539, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p3539 .nil)))) (by decide +kernel)
private theorem p250179263 : Nat.Prime 250179263 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (913063, 1)]) (.cons p2 (.cons p137 (.cons p913063 .nil))) (by decide +kernel)
private theorem p3502509683 : Nat.Prime 3502509683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (250179263, 1)]) (.cons p2 (.cons p7 (.cons p250179263 .nil))) (by decide +kernel)
private theorem row14794 : Covered 14794 14795 :=
  one (certified_pair (j:=14794) (d:=561) p3502508561 p3502509683 (by decide +kernel))
private theorem p3502982069 : Nat.Prime 3502982069 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (463, 1), (6043, 1)]) (.cons p2 (.cons p313 (.cons p463 (.cons p6043 .nil)))) (by decide +kernel)
private theorem p2159669 : Nat.Prime 2159669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (137, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p563 .nil)))) (by decide +kernel)
private theorem p3502983119 : Nat.Prime 3502983119 :=
  certified_prime (a:=11) (f:=[(2, 1), (811, 1), (2159669, 1)]) (.cons p2 (.cons p811 (.cons p2159669 .nil))) (by decide +kernel)
private theorem row14795 : Covered 14795 14796 :=
  one (certified_pair (j:=14795) (d:=525) p3502982069 p3502983119 (by decide +kernel))
private theorem p26737 : Nat.Prime 26737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p3503456059 : Nat.Prime 3503456059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (21839, 1), (26737, 1)]) (.cons p2 (.cons p3 (.cons p21839 (.cons p26737 .nil)))) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p48659113 : Nat.Prime 48659113 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (137, 1), (4933, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p4933 .nil)))) (by decide +kernel)
private theorem p3503456137 : Nat.Prime 3503456137 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (48659113, 1)]) (.cons p2 (.cons p3 (.cons p48659113 .nil))) (by decide +kernel)
private theorem row14796 : Covered 14796 14797 :=
  one (certified_pair (j:=14796) (d:=39) p3503456059 p3503456137 (by decide +kernel))
private theorem p36251 : Nat.Prime 36251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p72503 : Nat.Prime 72503 :=
  certified_prime (a:=5) (f:=[(2, 1), (36251, 1)]) (.cons p2 (.cons p36251 .nil)) (by decide +kernel)
private theorem p1015043 : Nat.Prime 1015043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (72503, 1)]) (.cons p2 (.cons p7 (.cons p72503 .nil))) (by decide +kernel)
private theorem p3503928437 : Nat.Prime 3503928437 :=
  certified_prime (a:=2) (f:=[(2, 2), (863, 1), (1015043, 1)]) (.cons p2 (.cons p863 (.cons p1015043 .nil))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p350393083 : Nat.Prime 350393083 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (881, 1), (5099, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p881 (.cons p5099 .nil))))) (by decide +kernel)
private theorem p3503930831 : Nat.Prime 3503930831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (350393083, 1)]) (.cons p2 (.cons p5 (.cons p350393083 .nil))) (by decide +kernel)
private theorem row14797 : Covered 14797 14798 :=
  one (certified_pair (j:=14797) (d:=1197) p3503928437 p3503930831 (by decide +kernel))
private theorem p3504403037 : Nat.Prime 3504403037 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (53, 1), (647, 1), (881, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p647 (.cons p881 .nil))))) (by decide +kernel)
private theorem p1625419 : Nat.Prime 1625419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (73, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p1752201683 : Nat.Prime 1752201683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (1625419, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1625419 .nil)))) (by decide +kernel)
private theorem p3504403367 : Nat.Prime 3504403367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1752201683, 1)]) (.cons p2 (.cons p1752201683 .nil)) (by decide +kernel)
private theorem row14798 : Covered 14798 14799 :=
  one (certified_pair (j:=14798) (d:=165) p3504403037 p3504403367 (by decide +kernel))
private theorem p3504876391 : Nat.Prime 3504876391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (41, 1), (61, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 (.cons p61 (.cons p677 .nil))))))) (by decide +kernel)
private theorem p292073101 : Nat.Prime 292073101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (67, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem p3504877213 : Nat.Prime 3504877213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (292073101, 1)]) (.cons p2 (.cons p3 (.cons p292073101 .nil))) (by decide +kernel)
private theorem row14799 : Covered 14799 14800 :=
  one (certified_pair (j:=14799) (d:=411) p3504876391 p3504877213 (by decide +kernel))
private theorem p62533 : Nat.Prime 62533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p17884439 : Nat.Prime 17884439 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (13, 1), (62533, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p62533 .nil)))) (by decide +kernel)
private theorem p250382147 : Nat.Prime 250382147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17884439, 1)]) (.cons p2 (.cons p7 (.cons p17884439 .nil))) (by decide +kernel)
private theorem p3505350059 : Nat.Prime 3505350059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (250382147, 1)]) (.cons p2 (.cons p7 (.cons p250382147 .nil))) (by decide +kernel)
private theorem p1251911 : Nat.Prime 1251911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p599 .nil))))) (by decide +kernel)
private theorem p438168851 : Nat.Prime 438168851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (1251911, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1251911 .nil)))) (by decide +kernel)
private theorem p3505350809 : Nat.Prime 3505350809 :=
  certified_prime (a:=3) (f:=[(2, 3), (438168851, 1)]) (.cons p2 (.cons p438168851 .nil)) (by decide +kernel)
private theorem row14800 : Covered 14800 14801 :=
  one (certified_pair (j:=14800) (d:=375) p3505350059 p3505350809 (by decide +kernel))
private theorem p7427593 : Nat.Prime 7427593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (137, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p251 .nil)))) (by decide +kernel)
private theorem p3505823897 : Nat.Prime 3505823897 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (7427593, 1)]) (.cons p2 (.cons p59 (.cons p7427593 .nil))) (by decide +kernel)
private theorem p911077 : Nat.Prime 911077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (3301, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3301 .nil)))) (by decide +kernel)
private theorem p1752912149 : Nat.Prime 1752912149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (911077, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p911077 .nil)))) (by decide +kernel)
private theorem p3505824299 : Nat.Prime 3505824299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1752912149, 1)]) (.cons p2 (.cons p1752912149 .nil)) (by decide +kernel)
private theorem row14801 : Covered 14801 14802 :=
  one (certified_pair (j:=14801) (d:=201) p3505823897 p3505824299 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p3506297761 : Nat.Prime 3506297761 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 3), (5, 1), (7, 1), (47, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p2467 .nil)))))) (by decide +kernel)
private theorem p578597 : Nat.Prime 578597 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (1831, 1)]) (.cons p2 (.cons p79 (.cons p1831 .nil))) (by decide +kernel)
private theorem p584382971 : Nat.Prime 584382971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (101, 1), (578597, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p578597 .nil)))) (by decide +kernel)
private theorem p3506297827 : Nat.Prime 3506297827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (584382971, 1)]) (.cons p2 (.cons p3 (.cons p584382971 .nil))) (by decide +kernel)
private theorem row14802 : Covered 14802 14803 :=
  one (certified_pair (j:=14802) (d:=33) p3506297761 p3506297827 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p42703 : Nat.Prime 42703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p647 .nil)))) (by decide +kernel)
private theorem p3506770361 : Nat.Prime 3506770361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2053, 1), (42703, 1)]) (.cons p2 (.cons p5 (.cons p2053 (.cons p42703 .nil)))) (by decide +kernel)
private theorem p136429 : Nat.Prime 136429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11369, 1)]) (.cons p2 (.cons p3 (.cons p11369 .nil))) (by decide +kernel)
private theorem p2455723 : Nat.Prime 2455723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (136429, 1)]) (.cons p2 (.cons p3 (.cons p136429 .nil))) (by decide +kernel)
private theorem p14734339 : Nat.Prime 14734339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2455723, 1)]) (.cons p2 (.cons p3 (.cons p2455723 .nil))) (by decide +kernel)
private theorem p3506772683 : Nat.Prime 3506772683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (14734339, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p14734339 .nil)))) (by decide +kernel)
private theorem row14803 : Covered 14803 14804 :=
  one (certified_pair (j:=14803) (d:=1161) p3506770361 p3506772683 (by decide +kernel))
private theorem p122323 : Nat.Prime 122323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p125258753 : Nat.Prime 125258753 :=
  certified_prime (a:=3) (f:=[(2, 10), (122323, 1)]) (.cons p2 (.cons p122323 .nil)) (by decide +kernel)
private theorem p1753622543 : Nat.Prime 1753622543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (125258753, 1)]) (.cons p2 (.cons p7 (.cons p125258753 .nil))) (by decide +kernel)
private theorem p3507245087 : Nat.Prime 3507245087 :=
  certified_prime (a:=5) (f:=[(2, 1), (1753622543, 1)]) (.cons p2 (.cons p1753622543 .nil)) (by decide +kernel)
private theorem p27361 : Nat.Prime 27361 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1149163 : Nat.Prime 1149163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (27361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27361 .nil)))) (by decide +kernel)
private theorem p3507245477 : Nat.Prime 3507245477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (109, 1), (1149163, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p1149163 .nil)))) (by decide +kernel)
private theorem row14804 : Covered 14804 14805 :=
  one (certified_pair (j:=14804) (d:=195) p3507245087 p3507245477 (by decide +kernel))
private theorem p104471 : Nat.Prime 104471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p337 .nil)))) (by decide +kernel)
private theorem p3507718297 : Nat.Prime 3507718297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1399, 1), (104471, 1)]) (.cons p2 (.cons p3 (.cons p1399 (.cons p104471 .nil)))) (by decide +kernel)
private theorem p2598311 : Nat.Prime 2598311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p23 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p3507719851 : Nat.Prime 3507719851 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 2), (2598311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2598311 .nil)))) (by decide +kernel)
private theorem row14805 : Covered 14805 14806 :=
  one (certified_pair (j:=14805) (d:=777) p3507718297 p3507719851 (by decide +kernel))
private theorem p972337 : Nat.Prime 972337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (47, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p431 .nil)))) (by decide +kernel)
private theorem p3889349 : Nat.Prime 3889349 :=
  certified_prime (a:=2) (f:=[(2, 2), (972337, 1)]) (.cons p2 (.cons p972337 .nil)) (by decide +kernel)
private theorem p3508192799 : Nat.Prime 3508192799 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (41, 1), (3889349, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p3889349 .nil)))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p183713 : Nat.Prime 183713 :=
  certified_prime (a:=3) (f:=[(2, 5), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p367427 : Nat.Prime 367427 :=
  certified_prime (a:=2) (f:=[(2, 1), (183713, 1)]) (.cons p2 (.cons p183713 .nil)) (by decide +kernel)
private theorem p3508192997 : Nat.Prime 3508192997 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (31, 1), (367427, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p367427 .nil))))) (by decide +kernel)
private theorem row14806 : Covered 14806 14807 :=
  one (certified_pair (j:=14806) (d:=99) p3508192799 p3508192997 (by decide +kernel))
private theorem p3987121 : Nat.Prime 3987121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p449 .nil))))) (by decide +kernel)
private theorem p3508666481 : Nat.Prime 3508666481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (3987121, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3987121 .nil)))) (by decide +kernel)
private theorem p27043 : Nat.Prime 27043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4507, 1)]) (.cons p2 (.cons p3 (.cons p4507 .nil))) (by decide +kernel)
private theorem p103196089 : Nat.Prime 103196089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (53, 1), (27043, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p27043 .nil)))) (by decide +kernel)
private theorem p3508667027 : Nat.Prime 3508667027 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (103196089, 1)]) (.cons p2 (.cons p17 (.cons p103196089 .nil))) (by decide +kernel)
private theorem row14807 : Covered 14807 14808 :=
  one (certified_pair (j:=14807) (d:=273) p3508666481 p3508667027 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p34631 : Nat.Prime 34631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p3463 .nil))) (by decide +kernel)
private theorem p69263 : Nat.Prime 69263 :=
  certified_prime (a:=5) (f:=[(2, 1), (34631, 1)]) (.cons p2 (.cons p34631 .nil)) (by decide +kernel)
private theorem p3509140633 : Nat.Prime 3509140633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2111, 1), (69263, 1)]) (.cons p2 (.cons p3 (.cons p2111 (.cons p69263 .nil)))) (by decide +kernel)
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3509140651 : Nat.Prime 3509140651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (173, 1), (4663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p173 (.cons p4663 .nil)))))) (by decide +kernel)
private theorem row14808 : Covered 14808 14809 :=
  one (certified_pair (j:=14808) (d:=9) p3509140633 p3509140651 (by decide +kernel))
private theorem p16823 : Nat.Prime 16823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (647, 1)]) (.cons p2 (.cons p13 (.cons p647 .nil))) (by decide +kernel)
private theorem p350961427 : Nat.Prime 350961427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (61, 1), (16823, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p16823 .nil))))) (by decide +kernel)
private theorem p3509614271 : Nat.Prime 3509614271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (350961427, 1)]) (.cons p2 (.cons p5 (.cons p350961427 .nil))) (by decide +kernel)
private theorem p4569811 : Nat.Prime 4569811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p463 .nil)))))) (by decide +kernel)
private theorem p877403713 : Nat.Prime 877403713 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (4569811, 1)]) (.cons p2 (.cons p3 (.cons p4569811 .nil))) (by decide +kernel)
private theorem p3509614853 : Nat.Prime 3509614853 :=
  certified_prime (a:=2) (f:=[(2, 2), (877403713, 1)]) (.cons p2 (.cons p877403713 .nil)) (by decide +kernel)
private theorem row14809 : Covered 14809 14810 :=
  one (certified_pair (j:=14809) (d:=291) p3509614271 p3509614853 (by decide +kernel))
private theorem p26713 : Nat.Prime 26713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p35100883 : Nat.Prime 35100883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (73, 1), (26713, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p26713 .nil)))) (by decide +kernel)
private theorem p3510088301 : Nat.Prime 3510088301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (35100883, 1)]) (.cons p2 (.cons p5 (.cons p35100883 .nil))) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p116243 : Nat.Prime 116243 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p232487 : Nat.Prime 232487 :=
  certified_prime (a:=5) (f:=[(2, 1), (116243, 1)]) (.cons p2 (.cons p116243 .nil)) (by decide +kernel)
private theorem p3510088727 : Nat.Prime 3510088727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7549, 1), (232487, 1)]) (.cons p2 (.cons p7549 (.cons p232487 .nil))) (by decide +kernel)
private theorem row14810 : Covered 14810 14811 :=
  one (certified_pair (j:=14810) (d:=213) p3510088301 p3510088727 (by decide +kernel))
private theorem p82153 : Nat.Prime 82153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p3510561997 : Nat.Prime 3510561997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1187, 1), (82153, 1)]) (.cons p2 (.cons p3 (.cons p1187 (.cons p82153 .nil)))) (by decide +kernel)
private theorem p250147 : Nat.Prime 250147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p3510562999 : Nat.Prime 3510562999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2339, 1), (250147, 1)]) (.cons p2 (.cons p3 (.cons p2339 (.cons p250147 .nil)))) (by decide +kernel)
private theorem row14811 : Covered 14811 14812 :=
  one (certified_pair (j:=14811) (d:=501) p3510561997 p3510562999 (by decide +kernel))
private theorem p1082317 : Nat.Prime 1082317 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (19, 1), (47, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p101 .nil))))) (by decide +kernel)
private theorem p3511036349 : Nat.Prime 3511036349 :=
  certified_prime (a:=2) (f:=[(2, 2), (811, 1), (1082317, 1)]) (.cons p2 (.cons p811 (.cons p1082317 .nil))) (by decide +kernel)
private theorem p140419 : Nat.Prime 140419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p269 .nil)))) (by decide +kernel)
private theorem p1755518339 : Nat.Prime 1755518339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (47, 1), (140419, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 (.cons p140419 .nil))))) (by decide +kernel)
private theorem p3511036679 : Nat.Prime 3511036679 :=
  certified_prime (a:=13) (f:=[(2, 1), (1755518339, 1)]) (.cons p2 (.cons p1755518339 .nil)) (by decide +kernel)
private theorem row14812 : Covered 14812 14813 :=
  one (certified_pair (j:=14812) (d:=165) p3511036349 p3511036679 (by decide +kernel))
private theorem p3511510553 : Nat.Prime 3511510553 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (59, 1), (191, 1), (3541, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p191 (.cons p3541 .nil))))) (by decide +kernel)
private theorem p374761 : Nat.Prime 374761 :=
  certified_prime (a:=47) (f:=[(2, 3), (3, 3), (5, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p3511510571 : Nat.Prime 3511510571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1), (374761, 1)]) (.cons p2 (.cons p5 (.cons p937 (.cons p374761 .nil)))) (by decide +kernel)
private theorem row14813 : Covered 14813 14814 :=
  one (certified_pair (j:=14813) (d:=9) p3511510553 p3511510571 (by decide +kernel))
private theorem p11593 : Nat.Prime 11593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3130111 : Nat.Prime 3130111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (11593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11593 .nil)))) (by decide +kernel)
private theorem p3511984543 : Nat.Prime 3511984543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (3130111, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p3130111 .nil))))) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p3037 .nil))) (by decide +kernel)
private theorem p72893 : Nat.Prime 72893 :=
  certified_prime (a:=2) (f:=[(2, 2), (18223, 1)]) (.cons p2 (.cons p18223 .nil)) (by decide +kernel)
private theorem p3511984741 : Nat.Prime 3511984741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (73, 1), (72893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 (.cons p72893 .nil)))))) (by decide +kernel)
private theorem row14814 : Covered 14814 14815 :=
  one (certified_pair (j:=14814) (d:=99) p3511984543 p3511984741 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p3512458721 : Nat.Prime 3512458721 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (31, 1), (239, 1), (2963, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p239 (.cons p2963 .nil))))) (by decide +kernel)
private theorem p44203 : Nat.Prime 44203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p139 .nil)))) (by decide +kernel)
private theorem p3512458787 : Nat.Prime 3512458787 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (593, 1), (44203, 1)]) (.cons p2 (.cons p67 (.cons p593 (.cons p44203 .nil)))) (by decide +kernel)
private theorem row14815 : Covered 14815 14816 :=
  one (certified_pair (j:=14815) (d:=33) p3512458721 p3512458787 (by decide +kernel))
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p33773 : Nat.Prime 33773 :=
  certified_prime (a:=2) (f:=[(2, 2), (8443, 1)]) (.cons p2 (.cons p8443 .nil)) (by decide +kernel)
private theorem p39919687 : Nat.Prime 39919687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (197, 1), (33773, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p33773 .nil)))) (by decide +kernel)
private theorem p3512932457 : Nat.Prime 3512932457 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (39919687, 1)]) (.cons p2 (.cons p11 (.cons p39919687 .nil))) (by decide +kernel)
private theorem p1786843 : Nat.Prime 1786843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (53, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p3512933339 : Nat.Prime 3512933339 :=
  certified_prime (a:=2) (f:=[(2, 1), (983, 1), (1786843, 1)]) (.cons p2 (.cons p983 (.cons p1786843 .nil))) (by decide +kernel)
private theorem row14816 : Covered 14816 14817 :=
  one (certified_pair (j:=14816) (d:=441) p3512932457 p3512933339 (by decide +kernel))
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p3513406807 : Nat.Prime 3513406807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (101, 1), (7079, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p101 (.cons p7079 .nil)))))) (by decide +kernel)
private theorem p3444517 : Nat.Prime 3444517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p587 .nil)))) (by decide +kernel)
private theorem p3513407341 : Nat.Prime 3513407341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (3444517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3444517 .nil))))) (by decide +kernel)
private theorem row14817 : Covered 14817 14818 :=
  one (certified_pair (j:=14817) (d:=267) p3513406807 p3513407341 (by decide +kernel))
private theorem p31373939 : Nat.Prime 31373939 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (157, 1), (2437, 1)]) (.cons p2 (.cons p41 (.cons p157 (.cons p2437 .nil)))) (by decide +kernel)
private theorem p250991513 : Nat.Prime 250991513 :=
  certified_prime (a:=3) (f:=[(2, 3), (31373939, 1)]) (.cons p2 (.cons p31373939 .nil)) (by decide +kernel)
private theorem p3513881183 : Nat.Prime 3513881183 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (250991513, 1)]) (.cons p2 (.cons p7 (.cons p250991513 .nil))) (by decide +kernel)
private theorem p185527 : Nat.Prime 185527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p937 .nil)))) (by decide +kernel)
private theorem p3513881381 : Nat.Prime 3513881381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (947, 1), (185527, 1)]) (.cons p2 (.cons p5 (.cons p947 (.cons p185527 .nil)))) (by decide +kernel)
private theorem row14818 : Covered 14818 14819 :=
  one (certified_pair (j:=14818) (d:=99) p3513881183 p3513881381 (by decide +kernel))
private theorem p12239 : Nat.Prime 12239 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p3514355417 : Nat.Prime 3514355417 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (251, 1), (12239, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p251 (.cons p12239 .nil))))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12641567 : Nat.Prime 12641567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (167, 1), (5407, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p5407 .nil)))) (by decide +kernel)
private theorem p3514355627 : Nat.Prime 3514355627 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (12641567, 1)]) (.cons p2 (.cons p139 (.cons p12641567 .nil))) (by decide +kernel)
private theorem row14819 : Covered 14819 14820 :=
  one (certified_pair (j:=14819) (d:=105) p3514355417 p3514355627 (by decide +kernel))
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3514829707 : Nat.Prime 3514829707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1999, 1), (32561, 1)]) (.cons p2 (.cons p3 (.cons p1999 (.cons p32561 .nil)))) (by decide +kernel)
private theorem p18503 : Nat.Prime 18503 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 2)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p3514829881 : Nat.Prime 3514829881 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (1583, 1), (18503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1583 (.cons p18503 .nil))))) (by decide +kernel)
private theorem row14820 : Covered 14820 14821 :=
  one (certified_pair (j:=14820) (d:=87) p3514829707 p3514829881 (by decide +kernel))
private theorem p3515304077 : Nat.Prime 3515304077 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (53, 1), (773, 1), (1129, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p773 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p25169 : Nat.Prime 25169 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (13, 1)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p15554443 : Nat.Prime 15554443 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (103, 1), (25169, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p25169 .nil)))) (by decide +kernel)
private theorem p3515304119 : Nat.Prime 3515304119 :=
  certified_prime (a:=13) (f:=[(2, 1), (113, 1), (15554443, 1)]) (.cons p2 (.cons p113 (.cons p15554443 .nil))) (by decide +kernel)
private theorem row14821 : Covered 14821 14822 :=
  one (certified_pair (j:=14821) (d:=21) p3515304077 p3515304119 (by decide +kernel))
private theorem p1329719 : Nat.Prime 1329719 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (199, 1), (257, 1)]) (.cons p2 (.cons p13 (.cons p199 (.cons p257 .nil)))) (by decide +kernel)
private theorem p2659439 : Nat.Prime 2659439 :=
  certified_prime (a:=17) (f:=[(2, 1), (1329719, 1)]) (.cons p2 (.cons p1329719 .nil)) (by decide +kernel)
private theorem p3515778359 : Nat.Prime 3515778359 :=
  certified_prime (a:=7) (f:=[(2, 1), (661, 1), (2659439, 1)]) (.cons p2 (.cons p661 (.cons p2659439 .nil))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p90697 : Nat.Prime 90697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3779, 1)]) (.cons p2 (.cons p3 (.cons p3779 .nil))) (by decide +kernel)
private theorem p3515778509 : Nat.Prime 3515778509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (881, 1), (90697, 1)]) (.cons p2 (.cons p11 (.cons p881 (.cons p90697 .nil)))) (by decide +kernel)
private theorem row14822 : Covered 14822 14823 :=
  one (certified_pair (j:=14822) (d:=75) p3515778359 p3515778509 (by decide +kernel))
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p22540081 : Nat.Prime 22540081 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (4943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p4943 .nil))))) (by decide +kernel)
private theorem p3516252637 : Nat.Prime 3516252637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (22540081, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p22540081 .nil)))) (by decide +kernel)
private theorem p3516252967 : Nat.Prime 3516252967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (211, 1), (521, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p521 (.cons p1777 .nil))))) (by decide +kernel)
private theorem row14823 : Covered 14823 14824 :=
  one (certified_pair (j:=14823) (d:=165) p3516252637 p3516252967 (by decide +kernel))
private theorem p7937 : Nat.Prime 7937 :=
  certified_prime (a:=3) (f:=[(2, 8), (31, 1)]) (.cons p2 (.cons p31 .nil)) (by decide +kernel)
private theorem p4206611 : Nat.Prime 4206611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (53, 1), (7937, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p7937 .nil)))) (by decide +kernel)
private theorem p3516726797 : Nat.Prime 3516726797 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (19, 1), (4206611, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p4206611 .nil)))) (by decide +kernel)
private theorem p261389 : Nat.Prime 261389 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (647, 1)]) (.cons p2 (.cons p101 (.cons p647 .nil))) (by decide +kernel)
private theorem p3516727607 : Nat.Prime 3516727607 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (31, 2), (261389, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p261389 .nil)))) (by decide +kernel)
private theorem row14824 : Covered 14824 14825 :=
  one (certified_pair (j:=14824) (d:=405) p3516726797 p3516727607 (by decide +kernel))
private theorem p352637 : Nat.Prime 352637 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (3833, 1)]) (.cons p2 (.cons p23 (.cons p3833 .nil))) (by decide +kernel)
private theorem p3517201439 : Nat.Prime 3517201439 :=
  certified_prime (a:=11) (f:=[(2, 1), (4987, 1), (352637, 1)]) (.cons p2 (.cons p4987 (.cons p352637 .nil))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3517201829 : Nat.Prime 3517201829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4591, 1), (27361, 1)]) (.cons p2 (.cons p7 (.cons p4591 (.cons p27361 .nil)))) (by decide +kernel)
private theorem row14825 : Covered 14825 14826 :=
  one (certified_pair (j:=14825) (d:=195) p3517201439 p3517201829 (by decide +kernel))
private theorem p9883 : Nat.Prime 9883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p9887 : Nat.Prime 9887 :=
  certified_prime (a:=5) (f:=[(2, 1), (4943, 1)]) (.cons p2 (.cons p4943 .nil)) (by decide +kernel)
private theorem p586279327 : Nat.Prime 586279327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9883, 1), (9887, 1)]) (.cons p2 (.cons p3 (.cons p9883 (.cons p9887 .nil)))) (by decide +kernel)
private theorem p3517675963 : Nat.Prime 3517675963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (586279327, 1)]) (.cons p2 (.cons p3 (.cons p586279327 .nil))) (by decide +kernel)
private theorem p81157 : Nat.Prime 81157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (6763, 1)]) (.cons p2 (.cons p3 (.cons p6763 .nil))) (by decide +kernel)
private theorem p486943 : Nat.Prime 486943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (81157, 1)]) (.cons p2 (.cons p3 (.cons p81157 .nil))) (by decide +kernel)
private theorem p3517676233 : Nat.Prime 3517676233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (43, 1), (486943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p486943 .nil))))) (by decide +kernel)
private theorem row14826 : Covered 14826 14827 :=
  one (certified_pair (j:=14826) (d:=135) p3517675963 p3517676233 (by decide +kernel))
private theorem p38729 : Nat.Prime 38729 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (103, 1)]) (.cons p2 (.cons p47 (.cons p103 .nil))) (by decide +kernel)
private theorem p464749 : Nat.Prime 464749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (38729, 1)]) (.cons p2 (.cons p3 (.cons p38729 .nil))) (by decide +kernel)
private theorem p3518149931 : Nat.Prime 3518149931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (757, 1), (464749, 1)]) (.cons p2 (.cons p5 (.cons p757 (.cons p464749 .nil)))) (by decide +kernel)
private theorem p9403 : Nat.Prime 9403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p46769 : Nat.Prime 46769 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (79, 1)]) (.cons p2 (.cons p37 (.cons p79 .nil))) (by decide +kernel)
private theorem p3518151257 : Nat.Prime 3518151257 :=
  certified_prime (a:=3) (f:=[(2, 3), (9403, 1), (46769, 1)]) (.cons p2 (.cons p9403 (.cons p46769 .nil))) (by decide +kernel)
private theorem row14827 : Covered 14827 14828 :=
  one (certified_pair (j:=14827) (d:=663) p3518149931 p3518151257 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p470153 : Nat.Prime 470153 :=
  certified_prime (a:=5) (f:=[(2, 3), (17, 1), (3457, 1)]) (.cons p2 (.cons p17 (.cons p3457 .nil))) (by decide +kernel)
private theorem p3518625053 : Nat.Prime 3518625053 :=
  certified_prime (a:=2) (f:=[(2, 2), (1871, 1), (470153, 1)]) (.cons p2 (.cons p1871 (.cons p470153 .nil))) (by decide +kernel)
private theorem p137339 : Nat.Prime 137339 :=
  certified_prime (a:=2) (f:=[(2, 1), (68669, 1)]) (.cons p2 (.cons p68669 .nil)) (by decide +kernel)
private theorem p351862519 : Nat.Prime 351862519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (137339, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p137339 .nil))))) (by decide +kernel)
private theorem p3518625191 : Nat.Prime 3518625191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (351862519, 1)]) (.cons p2 (.cons p5 (.cons p351862519 .nil))) (by decide +kernel)
private theorem row14828 : Covered 14828 14829 :=
  one (certified_pair (j:=14828) (d:=69) p3518625053 p3518625191 (by decide +kernel))
private theorem p6664961 : Nat.Prime 6664961 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (41, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p127 .nil)))) (by decide +kernel)
private theorem p13329923 : Nat.Prime 13329923 :=
  certified_prime (a:=2) (f:=[(2, 1), (6664961, 1)]) (.cons p2 (.cons p6664961 .nil)) (by decide +kernel)
private theorem p3519099673 : Nat.Prime 3519099673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13329923, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13329923 .nil)))) (by decide +kernel)
private theorem p374771 : Nat.Prime 374771 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (3407, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3407 .nil)))) (by decide +kernel)
private theorem p3519099691 : Nat.Prime 3519099691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (313, 1), (374771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 (.cons p374771 .nil))))) (by decide +kernel)
private theorem row14829 : Covered 14829 14830 :=
  one (certified_pair (j:=14829) (d:=9) p3519099673 p3519099691 (by decide +kernel))
private theorem p3519573857 : Nat.Prime 3519573857 :=
  certified_prime (a:=3) (f:=[(2, 5), (131, 1), (881, 1), (953, 1)]) (.cons p2 (.cons p131 (.cons p881 (.cons p953 .nil)))) (by decide +kernel)
private theorem p33029 : Nat.Prime 33029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (359, 1)]) (.cons p2 (.cons p23 (.cons p359 .nil))) (by decide +kernel)
private theorem p792697 : Nat.Prime 792697 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (33029, 1)]) (.cons p2 (.cons p3 (.cons p33029 .nil))) (by decide +kernel)
private theorem p351957469 : Nat.Prime 351957469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (792697, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p792697 .nil)))) (by decide +kernel)
private theorem p3519574691 : Nat.Prime 3519574691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (351957469, 1)]) (.cons p2 (.cons p5 (.cons p351957469 .nil))) (by decide +kernel)
private theorem row14830 : Covered 14830 14831 :=
  one (certified_pair (j:=14830) (d:=417) p3519573857 p3519574691 (by decide +kernel))
private theorem p111847 : Nat.Prime 111847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p1760024393 : Nat.Prime 1760024393 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (281, 1), (111847, 1)]) (.cons p2 (.cons p7 (.cons p281 (.cons p111847 .nil)))) (by decide +kernel)
private theorem p3520048787 : Nat.Prime 3520048787 :=
  certified_prime (a:=2) (f:=[(2, 1), (1760024393, 1)]) (.cons p2 (.cons p1760024393 .nil)) (by decide +kernel)
private theorem p1013839 : Nat.Prime 1013839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (101, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p239 .nil))))) (by decide +kernel)
private theorem p3520049009 : Nat.Prime 3520049009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31, 1), (1013839, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1013839 .nil)))) (by decide +kernel)
private theorem row14831 : Covered 14831 14832 :=
  one (certified_pair (j:=14831) (d:=111) p3520048787 p3520049009 (by decide +kernel))
private theorem p117350767 : Nat.Prime 117350767 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 2), (13, 1), (659, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p659 (.cons p761 .nil))))) (by decide +kernel)
private theorem p3520523011 : Nat.Prime 3520523011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (117350767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p117350767 .nil)))) (by decide +kernel)
private theorem p130043 : Nat.Prime 130043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p257 .nil)))) (by decide +kernel)
private theorem p3520524097 : Nat.Prime 3520524097 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (47, 1), (130043, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p130043 .nil)))) (by decide +kernel)
private theorem row14832 : Covered 14832 14833 :=
  one (certified_pair (j:=14832) (d:=543) p3520523011 p3520524097 (by decide +kernel))
private theorem p3520998071 : Nat.Prime 3520998071 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (37, 1), (67, 1), (173, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p67 (.cons p173 (.cons p821 .nil)))))) (by decide +kernel)
private theorem p35851 : Nat.Prime 35851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 .nil)))) (by decide +kernel)
private theorem p3520998413 : Nat.Prime 3520998413 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (571, 1), (35851, 1)]) (.cons p2 (.cons p43 (.cons p571 (.cons p35851 .nil)))) (by decide +kernel)
private theorem row14833 : Covered 14833 14834 :=
  one (certified_pair (j:=14833) (d:=171) p3520998071 p3520998413 (by decide +kernel))
private theorem p232409 : Nat.Prime 232409 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (139, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p139 .nil)))) (by decide +kernel)
private theorem p464819 : Nat.Prime 464819 :=
  certified_prime (a:=2) (f:=[(2, 1), (232409, 1)]) (.cons p2 (.cons p232409 .nil)) (by decide +kernel)
private theorem p929639 : Nat.Prime 929639 :=
  certified_prime (a:=7) (f:=[(2, 1), (464819, 1)]) (.cons p2 (.cons p464819 .nil)) (by decide +kernel)
private theorem p3521472533 : Nat.Prime 3521472533 :=
  certified_prime (a:=2) (f:=[(2, 2), (947, 1), (929639, 1)]) (.cons p2 (.cons p947 (.cons p929639 .nil))) (by decide +kernel)
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p8189473 : Nat.Prime 8189473 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (23, 1), (3709, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3709 .nil)))) (by decide +kernel)
private theorem p3521473391 : Nat.Prime 3521473391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (43, 1), (8189473, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p8189473 .nil)))) (by decide +kernel)
private theorem row14834 : Covered 14834 14835 :=
  one (certified_pair (j:=14834) (d:=429) p3521472533 p3521473391 (by decide +kernel))
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p3521947591 : Nat.Prime 3521947591 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (1289, 1), (4337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1289 (.cons p4337 .nil)))))) (by decide +kernel)
private theorem p159769 : Nat.Prime 159769 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (7, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p317 .nil)))) (by decide +kernel)
private theorem p3521947837 : Nat.Prime 3521947837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (167, 1), (159769, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 (.cons p159769 .nil))))) (by decide +kernel)
private theorem row14835 : Covered 14835 14836 :=
  one (certified_pair (j:=14835) (d:=123) p3521947591 p3521947837 (by decide +kernel))
private theorem p33869447 : Nat.Prime 33869447 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (419, 1), (3109, 1)]) (.cons p2 (.cons p13 (.cons p419 (.cons p3109 .nil)))) (by decide +kernel)
private theorem p3522422489 : Nat.Prime 3522422489 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (33869447, 1)]) (.cons p2 (.cons p13 (.cons p33869447 .nil))) (by decide +kernel)
private theorem p33230401 : Nat.Prime 33230401 :=
  certified_prime (a:=44) (f:=[(2, 6), (3, 1), (5, 2), (7, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p3522422507 : Nat.Prime 3522422507 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (33230401, 1)]) (.cons p2 (.cons p53 (.cons p33230401 .nil))) (by decide +kernel)
private theorem row14836 : Covered 14836 14837 :=
  one (certified_pair (j:=14836) (d:=9) p3522422489 p3522422507 (by decide +kernel))
private theorem p51539 : Nat.Prime 51539 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (353, 1)]) (.cons p2 (.cons p73 (.cons p353 .nil))) (by decide +kernel)
private theorem p3522896807 : Nat.Prime 3522896807 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (239, 1), (51539, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p239 (.cons p51539 .nil))))) (by decide +kernel)
private theorem p12251 : Nat.Prime 12251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p13549607 : Nat.Prime 13549607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (79, 1), (12251, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p12251 .nil)))) (by decide +kernel)
private theorem p3522897821 : Nat.Prime 3522897821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (13549607, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p13549607 .nil)))) (by decide +kernel)
private theorem row14837 : Covered 14837 14838 :=
  one (certified_pair (j:=14837) (d:=507) p3522896807 p3522897821 (by decide +kernel))
private theorem p3011429 : Nat.Prime 3011429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (131, 1), (821, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p821 .nil)))) (by decide +kernel)
private theorem p3523371931 : Nat.Prime 3523371931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (3011429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p3011429 .nil))))) (by decide +kernel)
private theorem p3523372393 : Nat.Prime 3523372393 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (41, 1), (151, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p151 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem row14838 : Covered 14838 14839 :=
  one (certified_pair (j:=14838) (d:=231) p3523371931 p3523372393 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p3523846901 : Nat.Prime 3523846901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (1187, 1), (4241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1187 (.cons p4241 .nil))))) (by decide +kernel)
private theorem p11317 : Nat.Prime 11317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p882727 : Nat.Prime 882727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (11317, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11317 .nil)))) (by decide +kernel)
private theorem p3530909 : Nat.Prime 3530909 :=
  certified_prime (a:=2) (f:=[(2, 2), (882727, 1)]) (.cons p2 (.cons p882727 .nil)) (by decide +kernel)
private theorem p3523847183 : Nat.Prime 3523847183 :=
  certified_prime (a:=5) (f:=[(2, 1), (499, 1), (3530909, 1)]) (.cons p2 (.cons p499 (.cons p3530909 .nil))) (by decide +kernel)
private theorem row14839 : Covered 14839 14840 :=
  one (certified_pair (j:=14839) (d:=141) p3523846901 p3523847183 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p7404037 : Nat.Prime 7404037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (9209, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p9209 .nil)))) (by decide +kernel)
private theorem p251737259 : Nat.Prime 251737259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (7404037, 1)]) (.cons p2 (.cons p17 (.cons p7404037 .nil))) (by decide +kernel)
private theorem p3524321627 : Nat.Prime 3524321627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (251737259, 1)]) (.cons p2 (.cons p7 (.cons p251737259 .nil))) (by decide +kernel)
private theorem p21277 : Nat.Prime 21277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p3524322281 : Nat.Prime 3524322281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (101, 1), (21277, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p101 (.cons p21277 .nil))))) (by decide +kernel)
private theorem row14840 : Covered 14840 14841 :=
  one (certified_pair (j:=14840) (d:=327) p3524321627 p3524322281 (by decide +kernel))
private theorem p3524796763 : Nat.Prime 3524796763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (59, 1), (89, 1), (6581, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p89 (.cons p6581 .nil)))))) (by decide +kernel)
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p3524797033 : Nat.Prime 3524797033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (43, 1), (293, 1), (11657, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p293 (.cons p11657 .nil))))) (by decide +kernel)
private theorem row14841 : Covered 14841 14842 :=
  one (certified_pair (j:=14841) (d:=135) p3524796763 p3524797033 (by decide +kernel))
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p27239 : Nat.Prime 27239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13619, 1)]) (.cons p2 (.cons p13619 .nil)) (by decide +kernel)
private theorem p352527139 : Nat.Prime 352527139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (719, 1), (27239, 1)]) (.cons p2 (.cons p3 (.cons p719 (.cons p27239 .nil)))) (by decide +kernel)
private theorem p3525271391 : Nat.Prime 3525271391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (352527139, 1)]) (.cons p2 (.cons p5 (.cons p352527139 .nil))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p15017 : Nat.Prime 15017 :=
  certified_prime (a:=3) (f:=[(2, 3), (1877, 1)]) (.cons p2 (.cons p1877 .nil)) (by decide +kernel)
private theorem p3363809 : Nat.Prime 3363809 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (15017, 1)]) (.cons p2 (.cons p7 (.cons p15017 .nil))) (by decide +kernel)
private theorem p6727619 : Nat.Prime 6727619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3363809, 1)]) (.cons p2 (.cons p3363809 .nil)) (by decide +kernel)
private theorem p3525272357 : Nat.Prime 3525272357 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (6727619, 1)]) (.cons p2 (.cons p131 (.cons p6727619 .nil))) (by decide +kernel)
private theorem row14842 : Covered 14842 14843 :=
  one (certified_pair (j:=14842) (d:=483) p3525271391 p3525272357 (by decide +kernel))
private theorem p90191 : Nat.Prime 90191 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p311 .nil)))) (by decide +kernel)
private theorem p3525746573 : Nat.Prime 3525746573 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (337, 1), (90191, 1)]) (.cons p2 (.cons p29 (.cons p337 (.cons p90191 .nil)))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p50367817 : Nat.Prime 50367817 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (239, 1), (2927, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p2927 .nil)))) (by decide +kernel)
private theorem p3525747191 : Nat.Prime 3525747191 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (50367817, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p50367817 .nil)))) (by decide +kernel)
private theorem row14843 : Covered 14843 14844 :=
  one (certified_pair (j:=14843) (d:=309) p3525746573 p3525747191 (by decide +kernel))
private theorem p28921 : Nat.Prime 28921 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p3526221847 : Nat.Prime 3526221847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2903, 1), (28921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2903 (.cons p28921 .nil))))) (by decide +kernel)
private theorem p8904601 : Nat.Prime 8904601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 2), (17, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p97 .nil))))) (by decide +kernel)
private theorem p3526221997 : Nat.Prime 3526221997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (8904601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8904601 .nil)))) (by decide +kernel)
private theorem row14844 : Covered 14844 14845 :=
  one (certified_pair (j:=14844) (d:=75) p3526221847 p3526221997 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3658399 : Nat.Prime 3658399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (293, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p2081 .nil)))) (by decide +kernel)
private theorem p3526696637 : Nat.Prime 3526696637 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (3658399, 1)]) (.cons p2 (.cons p241 (.cons p3658399 .nil))) (by decide +kernel)
private theorem p3526697351 : Nat.Prime 3526697351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (19, 1), (349, 1), (967, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p349 (.cons p967 .nil)))))) (by decide +kernel)
private theorem row14845 : Covered 14845 14846 :=
  one (certified_pair (j:=14845) (d:=357) p3526696637 p3526697351 (by decide +kernel))
private theorem p1049129 : Nat.Prime 1049129 :=
  certified_prime (a:=3) (f:=[(2, 3), (199, 1), (659, 1)]) (.cons p2 (.cons p199 (.cons p659 .nil))) (by decide +kernel)
private theorem p3527171699 : Nat.Prime 3527171699 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 2), (1049129, 1)]) (.cons p2 (.cons p41 (.cons p1049129 .nil))) (by decide +kernel)
private theorem p12391 : Nat.Prime 12391 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p17791 : Nat.Prime 17791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p3527172497 : Nat.Prime 3527172497 :=
  certified_prime (a:=3) (f:=[(2, 4), (12391, 1), (17791, 1)]) (.cons p2 (.cons p12391 (.cons p17791 .nil))) (by decide +kernel)
private theorem row14846 : Covered 14846 14847 :=
  one (certified_pair (j:=14846) (d:=399) p3527171699 p3527172497 (by decide +kernel))
private theorem p19447 : Nat.Prime 19447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p3527646907 : Nat.Prime 3527646907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (617, 1), (19447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p617 (.cons p19447 .nil))))) (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3527647561 : Nat.Prime 3527647561 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (113, 1), (5101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p113 (.cons p5101 .nil)))))) (by decide +kernel)
private theorem row14847 : Covered 14847 14848 :=
  one (certified_pair (j:=14847) (d:=327) p3527646907 p3527647561 (by decide +kernel))

theorem block14336 : Covered 14336 14848 :=
  (join (join (join (join (join (join (join (join (join row14336 row14337) (join row14338 row14339)) (join (join row14340 row14341) (join row14342 row14343))) (join (join (join row14344 row14345) (join row14346 row14347)) (join (join row14348 row14349) (join row14350 row14351)))) (join (join (join (join row14352 row14353) (join row14354 row14355)) (join (join row14356 row14357) (join row14358 row14359))) (join (join (join row14360 row14361) (join row14362 row14363)) (join (join row14364 row14365) (join row14366 row14367))))) (join (join (join (join (join row14368 row14369) (join row14370 row14371)) (join (join row14372 row14373) (join row14374 row14375))) (join (join (join row14376 row14377) (join row14378 row14379)) (join (join row14380 row14381) (join row14382 row14383)))) (join (join (join (join row14384 row14385) (join row14386 row14387)) (join (join row14388 row14389) (join row14390 row14391))) (join (join (join row14392 row14393) (join row14394 row14395)) (join (join row14396 row14397) (join row14398 row14399)))))) (join (join (join (join (join (join row14400 row14401) (join row14402 row14403)) (join (join row14404 row14405) (join row14406 row14407))) (join (join (join row14408 row14409) (join row14410 row14411)) (join (join row14412 row14413) (join row14414 row14415)))) (join (join (join (join row14416 row14417) (join row14418 row14419)) (join (join row14420 row14421) (join row14422 row14423))) (join (join (join row14424 row14425) (join row14426 row14427)) (join (join row14428 row14429) (join row14430 row14431))))) (join (join (join (join (join row14432 row14433) (join row14434 row14435)) (join (join row14436 row14437) (join row14438 row14439))) (join (join (join row14440 row14441) (join row14442 row14443)) (join (join row14444 row14445) (join row14446 row14447)))) (join (join (join (join row14448 row14449) (join row14450 row14451)) (join (join row14452 row14453) (join row14454 row14455))) (join (join (join row14456 row14457) (join row14458 row14459)) (join (join row14460 row14461) (join row14462 row14463))))))) (join (join (join (join (join (join (join row14464 row14465) (join row14466 row14467)) (join (join row14468 row14469) (join row14470 row14471))) (join (join (join row14472 row14473) (join row14474 row14475)) (join (join row14476 row14477) (join row14478 row14479)))) (join (join (join (join row14480 row14481) (join row14482 row14483)) (join (join row14484 row14485) (join row14486 row14487))) (join (join (join row14488 row14489) (join row14490 row14491)) (join (join row14492 row14493) (join row14494 row14495))))) (join (join (join (join (join row14496 row14497) (join row14498 row14499)) (join (join row14500 row14501) (join row14502 row14503))) (join (join (join row14504 row14505) (join row14506 row14507)) (join (join row14508 row14509) (join row14510 row14511)))) (join (join (join (join row14512 row14513) (join row14514 row14515)) (join (join row14516 row14517) (join row14518 row14519))) (join (join (join row14520 row14521) (join row14522 row14523)) (join (join row14524 row14525) (join row14526 row14527)))))) (join (join (join (join (join (join row14528 row14529) (join row14530 row14531)) (join (join row14532 row14533) (join row14534 row14535))) (join (join (join row14536 row14537) (join row14538 row14539)) (join (join row14540 row14541) (join row14542 row14543)))) (join (join (join (join row14544 row14545) (join row14546 row14547)) (join (join row14548 row14549) (join row14550 row14551))) (join (join (join row14552 row14553) (join row14554 row14555)) (join (join row14556 row14557) (join row14558 row14559))))) (join (join (join (join (join row14560 row14561) (join row14562 row14563)) (join (join row14564 row14565) (join row14566 row14567))) (join (join (join row14568 row14569) (join row14570 row14571)) (join (join row14572 row14573) (join row14574 row14575)))) (join (join (join (join row14576 row14577) (join row14578 row14579)) (join (join row14580 row14581) (join row14582 row14583))) (join (join (join row14584 row14585) (join row14586 row14587)) (join (join row14588 row14589) (join row14590 row14591)))))))) (join (join (join (join (join (join (join (join row14592 row14593) (join row14594 row14595)) (join (join row14596 row14597) (join row14598 row14599))) (join (join (join row14600 row14601) (join row14602 row14603)) (join (join row14604 row14605) (join row14606 row14607)))) (join (join (join (join row14608 row14609) (join row14610 row14611)) (join (join row14612 row14613) (join row14614 row14615))) (join (join (join row14616 row14617) (join row14618 row14619)) (join (join row14620 row14621) (join row14622 row14623))))) (join (join (join (join (join row14624 row14625) (join row14626 row14627)) (join (join row14628 row14629) (join row14630 row14631))) (join (join (join row14632 row14633) (join row14634 row14635)) (join (join row14636 row14637) (join row14638 row14639)))) (join (join (join (join row14640 row14641) (join row14642 row14643)) (join (join row14644 row14645) (join row14646 row14647))) (join (join (join row14648 row14649) (join row14650 row14651)) (join (join row14652 row14653) (join row14654 row14655)))))) (join (join (join (join (join (join row14656 row14657) (join row14658 row14659)) (join (join row14660 row14661) (join row14662 row14663))) (join (join (join row14664 row14665) (join row14666 row14667)) (join (join row14668 row14669) (join row14670 row14671)))) (join (join (join (join row14672 row14673) (join row14674 row14675)) (join (join row14676 row14677) (join row14678 row14679))) (join (join (join row14680 row14681) (join row14682 row14683)) (join (join row14684 row14685) (join row14686 row14687))))) (join (join (join (join (join row14688 row14689) (join row14690 row14691)) (join (join row14692 row14693) (join row14694 row14695))) (join (join (join row14696 row14697) (join row14698 row14699)) (join (join row14700 row14701) (join row14702 row14703)))) (join (join (join (join row14704 row14705) (join row14706 row14707)) (join (join row14708 row14709) (join row14710 row14711))) (join (join (join row14712 row14713) (join row14714 row14715)) (join (join row14716 row14717) (join row14718 row14719))))))) (join (join (join (join (join (join (join row14720 row14721) (join row14722 row14723)) (join (join row14724 row14725) (join row14726 row14727))) (join (join (join row14728 row14729) (join row14730 row14731)) (join (join row14732 row14733) (join row14734 row14735)))) (join (join (join (join row14736 row14737) (join row14738 row14739)) (join (join row14740 row14741) (join row14742 row14743))) (join (join (join row14744 row14745) (join row14746 row14747)) (join (join row14748 row14749) (join row14750 row14751))))) (join (join (join (join (join row14752 row14753) (join row14754 row14755)) (join (join row14756 row14757) (join row14758 row14759))) (join (join (join row14760 row14761) (join row14762 row14763)) (join (join row14764 row14765) (join row14766 row14767)))) (join (join (join (join row14768 row14769) (join row14770 row14771)) (join (join row14772 row14773) (join row14774 row14775))) (join (join (join row14776 row14777) (join row14778 row14779)) (join (join row14780 row14781) (join row14782 row14783)))))) (join (join (join (join (join (join row14784 row14785) (join row14786 row14787)) (join (join row14788 row14789) (join row14790 row14791))) (join (join (join row14792 row14793) (join row14794 row14795)) (join (join row14796 row14797) (join row14798 row14799)))) (join (join (join (join row14800 row14801) (join row14802 row14803)) (join (join row14804 row14805) (join row14806 row14807))) (join (join (join row14808 row14809) (join row14810 row14811)) (join (join row14812 row14813) (join row14814 row14815))))) (join (join (join (join (join row14816 row14817) (join row14818 row14819)) (join (join row14820 row14821) (join row14822 row14823))) (join (join (join row14824 row14825) (join row14826 row14827)) (join (join row14828 row14829) (join row14830 row14831)))) (join (join (join (join row14832 row14833) (join row14834 row14835)) (join (join row14836 row14837) (join row14838 row14839))) (join (join (join row14840 row14841) (join row14842 row14843)) (join (join row14844 row14845) (join row14846 row14847)))))))))

end Erdos470PrimePairs.Finite
