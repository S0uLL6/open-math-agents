module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p104980409 : Nat.Prime 104980409 :=
  certified_prime (a:=6) (f:=[(2, 3), (13, 1), (877, 1), (1151, 1)]) (.cons p2 (.cons p13 (.cons p877 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p104980619 : Nat.Prime 104980619 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (499, 1), (2843, 1)]) (.cons p2 (.cons p37 (.cons p499 (.cons p2843 .nil)))) (by decide +kernel)
private theorem row2560 : Covered 2560 2561 :=
  one (certified_pair (j:=2560) (d:=105) p104980409 p104980619 (by decide +kernel))
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p105062417 : Nat.Prime 105062417 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (79, 1), (1933, 1)]) (.cons p2 (.cons p43 (.cons p79 (.cons p1933 .nil)))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p105062579 : Nat.Prime 105062579 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (347, 1), (3221, 1)]) (.cons p2 (.cons p47 (.cons p347 (.cons p3221 .nil)))) (by decide +kernel)
private theorem row2561 : Covered 2561 2562 :=
  one (certified_pair (j:=2561) (d:=81) p105062417 p105062579 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p604277 : Nat.Prime 604277 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (7951, 1)]) (.cons p2 (.cons p19 (.cons p7951 .nil))) (by decide +kernel)
private theorem p105144199 : Nat.Prime 105144199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (604277, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p604277 .nil)))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p105144829 : Nat.Prime 105144829 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (41, 1), (47, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p47 (.cons p4547 .nil))))) (by decide +kernel)
private theorem row2562 : Covered 2562 2563 :=
  one (certified_pair (j:=2562) (d:=315) p105144199 p105144829 (by decide +kernel))
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p154291 : Nat.Prime 154291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p139 .nil))))) (by decide +kernel)
private theorem p105226463 : Nat.Prime 105226463 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (154291, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p154291 .nil)))) (by decide +kernel)
private theorem p68329 : Nat.Prime 68329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p105226661 : Nat.Prime 105226661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (68329, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p68329 .nil))))) (by decide +kernel)
private theorem row2563 : Covered 2563 2564 :=
  one (certified_pair (j:=2563) (d:=99) p105226463 p105226661 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p7949 : Nat.Prime 7949 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p1144657 : Nat.Prime 1144657 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (7949, 1)]) (.cons p2 (.cons p3 (.cons p7949 .nil))) (by decide +kernel)
private theorem p52654223 : Nat.Prime 52654223 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1144657, 1)]) (.cons p2 (.cons p23 (.cons p1144657 .nil))) (by decide +kernel)
private theorem p105308447 : Nat.Prime 105308447 :=
  certified_prime (a:=5) (f:=[(2, 1), (52654223, 1)]) (.cons p2 (.cons p52654223 .nil)) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p1096967 : Nat.Prime 1096967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (31, 1), (1361, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p26327209 : Nat.Prime 26327209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1096967, 1)]) (.cons p2 (.cons p3 (.cons p1096967 .nil))) (by decide +kernel)
private theorem p105308837 : Nat.Prime 105308837 :=
  certified_prime (a:=2) (f:=[(2, 2), (26327209, 1)]) (.cons p2 (.cons p26327209 .nil)) (by decide +kernel)
private theorem row2564 : Covered 2564 2565 :=
  one (certified_pair (j:=2564) (d:=195) p105308447 p105308837 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p17565103 : Nat.Prime 17565103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (571, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p571 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p105390619 : Nat.Prime 105390619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17565103, 1)]) (.cons p2 (.cons p3 (.cons p17565103 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p105390889 : Nat.Prime 105390889 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (97, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p97 (.cons p2663 .nil))))) (by decide +kernel)
private theorem row2565 : Covered 2565 2566 :=
  one (certified_pair (j:=2565) (d:=135) p105390619 p105390889 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p280513 : Nat.Prime 280513 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p105472889 : Nat.Prime 105472889 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (280513, 1)]) (.cons p2 (.cons p47 (.cons p280513 .nil))) (by decide +kernel)
private theorem p28537 : Nat.Prime 28537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p684889 : Nat.Prime 684889 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (28537, 1)]) (.cons p2 (.cons p3 (.cons p28537 .nil))) (by decide +kernel)
private theorem p105472907 : Nat.Prime 105472907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (684889, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p684889 .nil)))) (by decide +kernel)
private theorem row2566 : Covered 2566 2567 :=
  one (certified_pair (j:=2566) (d:=9) p105472889 p105472907 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11399 : Nat.Prime 11399 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p41 (.cons p139 .nil))) (by decide +kernel)
private theorem p105554741 : Nat.Prime 105554741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (463, 1), (11399, 1)]) (.cons p2 (.cons p5 (.cons p463 (.cons p11399 .nil)))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p133277 : Nat.Prime 133277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p233 .nil)))) (by decide +kernel)
private theorem p4797973 : Nat.Prime 4797973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (133277, 1)]) (.cons p2 (.cons p3 (.cons p133277 .nil))) (by decide +kernel)
private theorem p105555407 : Nat.Prime 105555407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4797973, 1)]) (.cons p2 (.cons p11 (.cons p4797973 .nil))) (by decide +kernel)
private theorem row2567 : Covered 2567 2568 :=
  one (certified_pair (j:=2567) (d:=333) p105554741 p105555407 (by decide +kernel))
private theorem p57163 : Nat.Prime 57163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p8803103 : Nat.Prime 8803103 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (57163, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p57163 .nil)))) (by decide +kernel)
private theorem p105637237 : Nat.Prime 105637237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (8803103, 1)]) (.cons p2 (.cons p3 (.cons p8803103 .nil))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p105637327 : Nat.Prime 105637327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (331, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p331 (.cons p1237 .nil))))) (by decide +kernel)
private theorem row2568 : Covered 2568 2569 :=
  one (certified_pair (j:=2568) (d:=45) p105637237 p105637327 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p895927 : Nat.Prime 895927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p271 .nil))))) (by decide +kernel)
private theorem p105719387 : Nat.Prime 105719387 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (895927, 1)]) (.cons p2 (.cons p59 (.cons p895927 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p105719657 : Nat.Prime 105719657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (37, 2), (197, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p197 .nil)))) (by decide +kernel)
private theorem row2569 : Covered 2569 2570 :=
  one (certified_pair (j:=2569) (d:=135) p105719387 p105719657 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p26731 : Nat.Prime 26731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p105801299 : Nat.Prime 105801299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1979, 1), (26731, 1)]) (.cons p2 (.cons p1979 (.cons p26731 .nil))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p105802289 : Nat.Prime 105802289 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (541, 1), (719, 1)]) (.cons p2 (.cons p17 (.cons p541 (.cons p719 .nil)))) (by decide +kernel)
private theorem row2570 : Covered 2570 2571 :=
  one (certified_pair (j:=2570) (d:=495) p105801299 p105802289 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p105883873 : Nat.Prime 105883873 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (29, 1), (73, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 (.cons p521 .nil))))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p9931 : Nat.Prime 9931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p105884323 : Nat.Prime 105884323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1777, 1), (9931, 1)]) (.cons p2 (.cons p3 (.cons p1777 (.cons p9931 .nil)))) (by decide +kernel)
private theorem row2571 : Covered 2571 2572 :=
  one (certified_pair (j:=2571) (d:=225) p105883873 p105884323 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1431977 : Nat.Prime 1431977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (13, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p281 .nil)))) (by decide +kernel)
private theorem p105966299 : Nat.Prime 105966299 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1431977, 1)]) (.cons p2 (.cons p37 (.cons p1431977 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p73999 : Nat.Prime 73999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (4111, 1)]) (.cons p2 (.cons p3 (.cons p4111 .nil))) (by decide +kernel)
private theorem p105966569 : Nat.Prime 105966569 :=
  certified_prime (a:=6) (f:=[(2, 3), (179, 1), (73999, 1)]) (.cons p2 (.cons p179 (.cons p73999 .nil))) (by decide +kernel)
private theorem row2572 : Covered 2572 2573 :=
  one (certified_pair (j:=2572) (d:=135) p105966299 p105966569 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p106048361 : Nat.Prime 106048361 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (11, 1), (29, 1), (8311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p8311 .nil))))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4078817 : Nat.Prime 4078817 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (131, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p139 .nil)))) (by decide +kernel)
private theorem p106049243 : Nat.Prime 106049243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (4078817, 1)]) (.cons p2 (.cons p13 (.cons p4078817 .nil))) (by decide +kernel)
private theorem row2573 : Covered 2573 2574 :=
  one (certified_pair (j:=2573) (d:=441) p106048361 p106049243 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p157933 : Nat.Prime 157933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p107 .nil)))) (by decide +kernel)
private theorem p631733 : Nat.Prime 631733 :=
  certified_prime (a:=2) (f:=[(2, 2), (157933, 1)]) (.cons p2 (.cons p157933 .nil)) (by decide +kernel)
private theorem p8844263 : Nat.Prime 8844263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (631733, 1)]) (.cons p2 (.cons p7 (.cons p631733 .nil))) (by decide +kernel)
private theorem p17688527 : Nat.Prime 17688527 :=
  certified_prime (a:=5) (f:=[(2, 1), (8844263, 1)]) (.cons p2 (.cons p8844263 .nil)) (by decide +kernel)
private theorem p106131163 : Nat.Prime 106131163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17688527, 1)]) (.cons p2 (.cons p3 (.cons p17688527 .nil))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p294809 : Nat.Prime 294809 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (857, 1)]) (.cons p2 (.cons p43 (.cons p857 .nil))) (by decide +kernel)
private theorem p106131241 : Nat.Prime 106131241 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (294809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p294809 .nil)))) (by decide +kernel)
private theorem row2574 : Covered 2574 2575 :=
  one (certified_pair (j:=2574) (d:=39) p106131163 p106131241 (by decide +kernel))
private theorem p282481 : Nat.Prime 282481 :=
  certified_prime (a:=28) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 .nil))))) (by decide +kernel)
private theorem p106212857 : Nat.Prime 106212857 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (282481, 1)]) (.cons p2 (.cons p47 (.cons p282481 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p10621441 : Nat.Prime 10621441 :=
  certified_prime (a:=14) (f:=[(2, 9), (3, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 .nil)))) (by decide +kernel)
private theorem p106214411 : Nat.Prime 106214411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (10621441, 1)]) (.cons p2 (.cons p5 (.cons p10621441 .nil))) (by decide +kernel)
private theorem row2575 : Covered 2575 2576 :=
  one (certified_pair (j:=2575) (d:=777) p106212857 p106214411 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p19861 : Nat.Prime 19861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p26574019 : Nat.Prime 26574019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (223, 1), (19861, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p19861 .nil)))) (by decide +kernel)
private theorem p106296077 : Nat.Prime 106296077 :=
  certified_prime (a:=2) (f:=[(2, 2), (26574019, 1)]) (.cons p2 (.cons p26574019 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p189139 : Nat.Prime 189139 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (29, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p106296119 : Nat.Prime 106296119 :=
  certified_prime (a:=13) (f:=[(2, 1), (281, 1), (189139, 1)]) (.cons p2 (.cons p281 (.cons p189139 .nil))) (by decide +kernel)
private theorem row2576 : Covered 2576 2577 :=
  one (certified_pair (j:=2576) (d:=21) p106296077 p106296119 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p106378339 : Nat.Prime 106378339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (293, 1), (5501, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 (.cons p5501 .nil))))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p106378849 : Nat.Prime 106378849 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1), (67, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p67 (.cons p149 .nil))))) (by decide +kernel)
private theorem row2577 : Covered 2577 2578 :=
  one (certified_pair (j:=2577) (d:=255) p106378339 p106378849 (by decide +kernel))
private theorem p26615201 : Nat.Prime 26615201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (17, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p103 .nil))))) (by decide +kernel)
private theorem p53230403 : Nat.Prime 53230403 :=
  certified_prime (a:=2) (f:=[(2, 1), (26615201, 1)]) (.cons p2 (.cons p26615201 .nil)) (by decide +kernel)
private theorem p106460807 : Nat.Prime 106460807 :=
  certified_prime (a:=5) (f:=[(2, 1), (53230403, 1)]) (.cons p2 (.cons p53230403 .nil)) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p917771 : Nat.Prime 917771 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (1873, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1873 .nil)))) (by decide +kernel)
private theorem p106461437 : Nat.Prime 106461437 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (917771, 1)]) (.cons p2 (.cons p29 (.cons p917771 .nil))) (by decide +kernel)
private theorem row2578 : Covered 2578 2579 :=
  one (certified_pair (j:=2578) (d:=315) p106460807 p106461437 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p72577 : Nat.Prime 72577 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p106543037 : Nat.Prime 106543037 :=
  certified_prime (a:=2) (f:=[(2, 2), (367, 1), (72577, 1)]) (.cons p2 (.cons p367 (.cons p72577 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p47269 : Nat.Prime 47269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p106544327 : Nat.Prime 106544327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (23, 1), (47269, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47269 .nil)))) (by decide +kernel)
private theorem row2579 : Covered 2579 2580 :=
  one (certified_pair (j:=2579) (d:=645) p106543037 p106544327 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p32909 : Nat.Prime 32909 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (433, 1)]) (.cons p2 (.cons p19 (.cons p433 .nil))) (by decide +kernel)
private theorem p106625161 : Nat.Prime 106625161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5, 1), (32909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32909 .nil)))) (by decide +kernel)
private theorem p11927 : Nat.Prime 11927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p67 (.cons p89 .nil))) (by decide +kernel)
private theorem p17771231 : Nat.Prime 17771231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (149, 1), (11927, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p11927 .nil)))) (by decide +kernel)
private theorem p106627387 : Nat.Prime 106627387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17771231, 1)]) (.cons p2 (.cons p3 (.cons p17771231 .nil))) (by decide +kernel)
private theorem row2580 : Covered 2580 2581 :=
  one (certified_pair (j:=2580) (d:=1113) p106625161 p106627387 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p171007 : Nat.Prime 171007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2591 .nil)))) (by decide +kernel)
private theorem p26677093 : Nat.Prime 26677093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (171007, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p171007 .nil)))) (by decide +kernel)
private theorem p106708373 : Nat.Prime 106708373 :=
  certified_prime (a:=2) (f:=[(2, 2), (26677093, 1)]) (.cons p2 (.cons p26677093 .nil)) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p53354711 : Nat.Prime 53354711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (229, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p229 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p106709423 : Nat.Prime 106709423 :=
  certified_prime (a:=5) (f:=[(2, 1), (53354711, 1)]) (.cons p2 (.cons p53354711 .nil)) (by decide +kernel)
private theorem row2581 : Covered 2581 2582 :=
  one (certified_pair (j:=2581) (d:=525) p106708373 p106709423 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p875339 : Nat.Prime 875339 :=
  certified_prime (a:=2) (f:=[(2, 1), (541, 1), (809, 1)]) (.cons p2 (.cons p541 (.cons p809 .nil))) (by decide +kernel)
private theorem p106791359 : Nat.Prime 106791359 :=
  certified_prime (a:=11) (f:=[(2, 1), (61, 1), (875339, 1)]) (.cons p2 (.cons p61 (.cons p875339 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p13477 : Nat.Prime 13477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p1123 .nil))) (by decide +kernel)
private theorem p106791749 : Nat.Prime 106791749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (283, 1), (13477, 1)]) (.cons p2 (.cons p7 (.cons p283 (.cons p13477 .nil)))) (by decide +kernel)
private theorem row2582 : Covered 2582 2583 :=
  one (certified_pair (j:=2582) (d:=195) p106791359 p106791749 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p106874083 : Nat.Prime 106874083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (769, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p769 (.cons p1103 .nil))))) (by decide +kernel)
private theorem p44531 : Nat.Prime 44531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p73 .nil)))) (by decide +kernel)
private theorem p106874401 : Nat.Prime 106874401 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 2), (44531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44531 .nil)))) (by decide +kernel)
private theorem row2583 : Covered 2583 2584 :=
  one (certified_pair (j:=2583) (d:=159) p106874083 p106874401 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p106956893 : Nat.Prime 106956893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1153, 1), (3313, 1)]) (.cons p2 (.cons p7 (.cons p1153 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p106957031 : Nat.Prime 106957031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (281, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p281 (.cons p2239 .nil))))) (by decide +kernel)
private theorem row2584 : Covered 2584 2585 :=
  one (certified_pair (j:=2584) (d:=69) p106956893 p106957031 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p125339 : Nat.Prime 125339 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2161, 1)]) (.cons p2 (.cons p29 (.cons p2161 .nil))) (by decide +kernel)
private theorem p107039507 : Nat.Prime 107039507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (125339, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p125339 .nil)))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p107039921 : Nat.Prime 107039921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (19, 1), (5417, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p5417 .nil))))) (by decide +kernel)
private theorem row2585 : Covered 2585 2586 :=
  one (certified_pair (j:=2585) (d:=207) p107039507 p107039921 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p107122333 : Nat.Prime 107122333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2521, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p2521 (.cons p3541 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p107122663 : Nat.Prime 107122663 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 5), (227, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p971 .nil)))) (by decide +kernel)
private theorem row2586 : Covered 2586 2587 :=
  one (certified_pair (j:=2586) (d:=165) p107122333 p107122663 (by decide +kernel))
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p107205227 : Nat.Prime 107205227 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (107, 1), (7477, 1)]) (.cons p2 (.cons p67 (.cons p107 (.cons p7477 .nil)))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p31531 : Nat.Prime 31531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p107205401 : Nat.Prime 107205401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (31531, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31531 .nil)))) (by decide +kernel)
private theorem row2587 : Covered 2587 2588 :=
  one (certified_pair (j:=2587) (d:=87) p107205227 p107205401 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p47599 : Nat.Prime 47599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p7933 .nil))) (by decide +kernel)
private theorem p107288147 : Nat.Prime 107288147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (23, 1), (47599, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47599 .nil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6705511 : Nat.Prime 6705511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p863 .nil)))))) (by decide +kernel)
private theorem p107288177 : Nat.Prime 107288177 :=
  certified_prime (a:=3) (f:=[(2, 4), (6705511, 1)]) (.cons p2 (.cons p6705511 .nil)) (by decide +kernel)
private theorem row2588 : Covered 2588 2589 :=
  one (certified_pair (j:=2588) (d:=15) p107288147 p107288177 (by decide +kernel))
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p79889 : Nat.Prime 79889 :=
  certified_prime (a:=3) (f:=[(2, 4), (4993, 1)]) (.cons p2 (.cons p4993 .nil)) (by decide +kernel)
private theorem p107370817 : Nat.Prime 107370817 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (79889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79889 .nil)))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p596507 : Nat.Prime 596507 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (2953, 1)]) (.cons p2 (.cons p101 (.cons p2953 .nil))) (by decide +kernel)
private theorem p17895211 : Nat.Prime 17895211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (596507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p596507 .nil)))) (by decide +kernel)
private theorem p107371267 : Nat.Prime 107371267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17895211, 1)]) (.cons p2 (.cons p3 (.cons p17895211 .nil))) (by decide +kernel)
private theorem row2589 : Covered 2589 2590 :=
  one (certified_pair (j:=2589) (d:=225) p107370817 p107371267 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p107453699 : Nat.Prime 107453699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (101, 1), (1307, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p101 (.cons p1307 .nil))))) (by decide +kernel)
private theorem p419743 : Nat.Prime 419743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (2591, 1)]) (.cons p2 (.cons p3 (.cons p2591 .nil))) (by decide +kernel)
private theorem p107454209 : Nat.Prime 107454209 :=
  certified_prime (a:=3) (f:=[(2, 8), (419743, 1)]) (.cons p2 (.cons p419743 .nil)) (by decide +kernel)
private theorem row2590 : Covered 2590 2591 :=
  one (certified_pair (j:=2590) (d:=255) p107453699 p107454209 (by decide +kernel))
private theorem p122201 : Nat.Prime 122201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p13442111 : Nat.Prime 13442111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (122201, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p122201 .nil)))) (by decide +kernel)
private theorem p107536889 : Nat.Prime 107536889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13442111, 1)]) (.cons p2 (.cons p13442111 .nil)) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p13442113 : Nat.Prime 13442113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 4), (2593, 1)]) (.cons p2 (.cons p3 (.cons p2593 .nil))) (by decide +kernel)
private theorem p53768453 : Nat.Prime 53768453 :=
  certified_prime (a:=2) (f:=[(2, 2), (13442113, 1)]) (.cons p2 (.cons p13442113 .nil)) (by decide +kernel)
private theorem p107536907 : Nat.Prime 107536907 :=
  certified_prime (a:=2) (f:=[(2, 1), (53768453, 1)]) (.cons p2 (.cons p53768453 .nil)) (by decide +kernel)
private theorem row2591 : Covered 2591 2592 :=
  one (certified_pair (j:=2591) (d:=9) p107536889 p107536907 (by decide +kernel))
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p107619751 : Nat.Prime 107619751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (7, 1), (6833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6833 .nil))))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p107619997 : Nat.Prime 107619997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (199, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p199 (.cons p241 .nil)))))) (by decide +kernel)
private theorem row2592 : Covered 2592 2593 :=
  one (certified_pair (j:=2592) (d:=123) p107619751 p107619997 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p4142417 : Nat.Prime 4142417 :=
  certified_prime (a:=3) (f:=[(2, 4), (89, 1), (2909, 1)]) (.cons p2 (.cons p89 (.cons p2909 .nil))) (by decide +kernel)
private theorem p107702843 : Nat.Prime 107702843 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (4142417, 1)]) (.cons p2 (.cons p13 (.cons p4142417 .nil))) (by decide +kernel)
private theorem p207121 : Nat.Prime 207121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p863 .nil)))) (by decide +kernel)
private theorem p107702921 : Nat.Prime 107702921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (207121, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p207121 .nil)))) (by decide +kernel)
private theorem row2593 : Covered 2593 2594 :=
  one (certified_pair (j:=2593) (d:=39) p107702843 p107702921 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p10778587 : Nat.Prime 10778587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (19, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p1039 .nil)))))) (by decide +kernel)
private theorem p107785871 : Nat.Prime 107785871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (10778587, 1)]) (.cons p2 (.cons p5 (.cons p10778587 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p71287 : Nat.Prime 71287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 2)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p3849499 : Nat.Prime 3849499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (71287, 1)]) (.cons p2 (.cons p3 (.cons p71287 .nil))) (by decide +kernel)
private theorem p107785973 : Nat.Prime 107785973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3849499, 1)]) (.cons p2 (.cons p7 (.cons p3849499 .nil))) (by decide +kernel)
private theorem row2594 : Covered 2594 2595 :=
  one (certified_pair (j:=2594) (d:=51) p107785871 p107785973 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p107868169 : Nat.Prime 107868169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (19, 1), (29, 1), (2719, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p2719 .nil))))) (by decide +kernel)
private theorem p107869819 : Nat.Prime 107869819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (101, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p101 (.cons p431 .nil)))))) (by decide +kernel)
private theorem row2595 : Covered 2595 2596 :=
  one (certified_pair (j:=2595) (d:=825) p107868169 p107869819 (by decide +kernel))
private theorem p613363 : Nat.Prime 613363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p677 .nil)))) (by decide +kernel)
private theorem p2453453 : Nat.Prime 2453453 :=
  certified_prime (a:=2) (f:=[(2, 2), (613363, 1)]) (.cons p2 (.cons p613363 .nil)) (by decide +kernel)
private theorem p107951933 : Nat.Prime 107951933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2453453, 1)]) (.cons p2 (.cons p11 (.cons p2453453 .nil))) (by decide +kernel)
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p107952263 : Nat.Prime 107952263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (41, 1), (6299, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p41 (.cons p6299 .nil))))) (by decide +kernel)
private theorem row2596 : Covered 2596 2597 :=
  one (certified_pair (j:=2596) (d:=165) p107951933 p107952263 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p108035129 : Nat.Prime 108035129 :=
  certified_prime (a:=3) (f:=[(2, 3), (3301, 1), (4091, 1)]) (.cons p2 (.cons p3301 (.cons p4091 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p1459937 : Nat.Prime 1459937 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (1061, 1)]) (.cons p2 (.cons p43 (.cons p1061 .nil))) (by decide +kernel)
private theorem p108035339 : Nat.Prime 108035339 :=
  certified_prime (a:=6) (f:=[(2, 1), (37, 1), (1459937, 1)]) (.cons p2 (.cons p37 (.cons p1459937 .nil))) (by decide +kernel)
private theorem row2597 : Covered 2597 2598 :=
  one (certified_pair (j:=2597) (d:=105) p108035129 p108035339 (by decide +kernel))
private theorem p108117901 : Nat.Prime 108117901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (11, 1), (67, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p108118903 : Nat.Prime 108118903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (181, 1), (3433, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p181 (.cons p3433 .nil))))) (by decide +kernel)
private theorem row2598 : Covered 2598 2599 :=
  one (certified_pair (j:=2598) (d:=501) p108117901 p108118903 (by decide +kernel))
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p133253 : Nat.Prime 133253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4759, 1)]) (.cons p2 (.cons p7 (.cons p4759 .nil))) (by decide +kernel)
private theorem p108201437 : Nat.Prime 108201437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (133253, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p133253 .nil)))) (by decide +kernel)
private theorem p66463 : Nat.Prime 66463 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p53 .nil))))) (by decide +kernel)
private theorem p54100883 : Nat.Prime 54100883 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (37, 1), (66463, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p66463 .nil)))) (by decide +kernel)
private theorem p108201767 : Nat.Prime 108201767 :=
  certified_prime (a:=5) (f:=[(2, 1), (54100883, 1)]) (.cons p2 (.cons p54100883 .nil)) (by decide +kernel)
private theorem row2599 : Covered 2599 2600 :=
  one (certified_pair (j:=2599) (d:=165) p108201437 p108201767 (by decide +kernel))
private theorem p108284801 : Nat.Prime 108284801 :=
  certified_prime (a:=12) (f:=[(2, 7), (5, 2), (13, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p137 .nil))))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p86077 : Nat.Prime 86077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p108284867 : Nat.Prime 108284867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (86077, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p86077 .nil)))) (by decide +kernel)
private theorem row2600 : Covered 2600 2601 :=
  one (certified_pair (j:=2600) (d:=33) p108284801 p108284867 (by decide +kernel))
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p108368089 : Nat.Prime 108368089 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (23, 1), (47, 1), (4177, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 (.cons p4177 .nil))))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p108368107 : Nat.Prime 108368107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 3), (11, 1), (4787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p4787 .nil))))) (by decide +kernel)
private theorem row2601 : Covered 2601 2602 :=
  one (certified_pair (j:=2601) (d:=9) p108368089 p108368107 (by decide +kernel))
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p10845139 : Nat.Prime 10845139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (347, 1), (5209, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p5209 .nil)))) (by decide +kernel)
private theorem p108451391 : Nat.Prime 108451391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (10845139, 1)]) (.cons p2 (.cons p5 (.cons p10845139 .nil))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p108451397 : Nat.Prime 108451397 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 2), (127, 2)]) (.cons p2 (.cons p41 (.cons p127 .nil))) (by decide +kernel)
private theorem row2602 : Covered 2602 2603 :=
  one (certified_pair (j:=2602) (d:=3) p108451391 p108451397 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p54267263 : Nat.Prime 54267263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (631, 1), (6143, 1)]) (.cons p2 (.cons p7 (.cons p631 (.cons p6143 .nil)))) (by decide +kernel)
private theorem p108534527 : Nat.Prime 108534527 :=
  certified_prime (a:=5) (f:=[(2, 1), (54267263, 1)]) (.cons p2 (.cons p54267263 .nil)) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p204013 : Nat.Prime 204013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (1889, 1)]) (.cons p2 (.cons p3 (.cons p1889 .nil))) (by decide +kernel)
private theorem p108534917 : Nat.Prime 108534917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (204013, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p204013 .nil)))) (by decide +kernel)
private theorem row2603 : Covered 2603 2604 :=
  one (certified_pair (j:=2603) (d:=195) p108534527 p108534917 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p905143 : Nat.Prime 905143 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p937 .nil))))) (by decide +kernel)
private theorem p108617161 : Nat.Prime 108617161 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (905143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p905143 .nil)))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p9533 : Nat.Prime 9533 :=
  certified_prime (a:=2) (f:=[(2, 2), (2383, 1)]) (.cons p2 (.cons p2383 .nil)) (by decide +kernel)
private theorem p108619003 : Nat.Prime 108619003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (211, 1), (9533, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p9533 .nil)))) (by decide +kernel)
private theorem row2604 : Covered 2604 2605 :=
  one (certified_pair (j:=2604) (d:=921) p108617161 p108619003 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p108701471 : Nat.Prime 108701471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (67, 1), (8539, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 (.cons p8539 .nil))))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p108701477 : Nat.Prime 108701477 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (401, 2)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem row2605 : Covered 2605 2606 :=
  one (certified_pair (j:=2605) (d:=3) p108701471 p108701477 (by decide +kernel))
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7867 : Nat.Prime 7867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p108784877 : Nat.Prime 108784877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3457, 1), (7867, 1)]) (.cons p2 (.cons p3457 (.cons p7867 .nil))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p108784919 : Nat.Prime 108784919 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (97, 1), (2683, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p97 (.cons p2683 .nil))))) (by decide +kernel)
private theorem row2606 : Covered 2606 2607 :=
  one (certified_pair (j:=2606) (d:=21) p108784877 p108784919 (by decide +kernel))
private theorem p108868321 : Nat.Prime 108868321 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 3), (5, 1), (11, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p1649521 : Nat.Prime 1649521 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p79 .nil))))) (by decide +kernel)
private theorem p108868387 : Nat.Prime 108868387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (1649521, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1649521 .nil)))) (by decide +kernel)
private theorem row2607 : Covered 2607 2608 :=
  one (certified_pair (j:=2607) (d:=33) p108868321 p108868387 (by decide +kernel))
private theorem p36293 : Nat.Prime 36293 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (211, 1)]) (.cons p2 (.cons p43 (.cons p211 .nil))) (by decide +kernel)
private theorem p108951587 : Nat.Prime 108951587 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (79, 1), (36293, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p36293 .nil)))) (by decide +kernel)
private theorem p309523 : Nat.Prime 309523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p653 .nil)))) (by decide +kernel)
private theorem p108952097 : Nat.Prime 108952097 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (309523, 1)]) (.cons p2 (.cons p11 (.cons p309523 .nil))) (by decide +kernel)
private theorem row2608 : Covered 2608 2609 :=
  one (certified_pair (j:=2608) (d:=255) p108951587 p108952097 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p27258823 : Nat.Prime 27258823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (151, 1), (3343, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p3343 .nil)))) (by decide +kernel)
private theorem p109035293 : Nat.Prime 109035293 :=
  certified_prime (a:=2) (f:=[(2, 2), (27258823, 1)]) (.cons p2 (.cons p27258823 .nil)) (by decide +kernel)
private theorem p1557649 : Nat.Prime 1557649 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (29, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p373 .nil)))) (by decide +kernel)
private theorem p109035431 : Nat.Prime 109035431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1557649, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1557649 .nil)))) (by decide +kernel)
private theorem row2609 : Covered 2609 2610 :=
  one (certified_pair (j:=2609) (d:=69) p109035293 p109035431 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p56131 : Nat.Prime 56131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p673573 : Nat.Prime 673573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (56131, 1)]) (.cons p2 (.cons p3 (.cons p56131 .nil))) (by decide +kernel)
private theorem p109118827 : Nat.Prime 109118827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (673573, 1)]) (.cons p2 (.cons p3 (.cons p673573 .nil))) (by decide +kernel)
private theorem p36373 : Nat.Prime 36373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p433 .nil)))) (by decide +kernel)
private theorem p109119001 : Nat.Prime 109119001 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 3), (36373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36373 .nil)))) (by decide +kernel)
private theorem row2610 : Covered 2610 2611 :=
  one (certified_pair (j:=2610) (d:=87) p109118827 p109119001 (by decide +kernel))
private theorem p17257 : Nat.Prime 17257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p109202297 : Nat.Prime 109202297 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1), (17257, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p17257 .nil)))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p109202699 : Nat.Prime 109202699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2213, 1), (2243, 1)]) (.cons p2 (.cons p11 (.cons p2213 (.cons p2243 .nil)))) (by decide +kernel)
private theorem row2611 : Covered 2611 2612 :=
  one (certified_pair (j:=2611) (d:=201) p109202297 p109202699 (by decide +kernel))
private theorem p27431 : Nat.Prime 27431 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p164587 : Nat.Prime 164587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (27431, 1)]) (.cons p2 (.cons p3 (.cons p27431 .nil))) (by decide +kernel)
private theorem p109285769 : Nat.Prime 109285769 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (164587, 1)]) (.cons p2 (.cons p83 (.cons p164587 .nil))) (by decide +kernel)
private theorem p369211 : Nat.Prime 369211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p397 .nil))))) (by decide +kernel)
private theorem p54643229 : Nat.Prime 54643229 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (369211, 1)]) (.cons p2 (.cons p37 (.cons p369211 .nil))) (by decide +kernel)
private theorem p109286459 : Nat.Prime 109286459 :=
  certified_prime (a:=2) (f:=[(2, 1), (54643229, 1)]) (.cons p2 (.cons p54643229 .nil)) (by decide +kernel)
private theorem row2612 : Covered 2612 2613 :=
  one (certified_pair (j:=2612) (d:=345) p109285769 p109286459 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p21521 : Nat.Prime 21521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p109369723 : Nat.Prime 109369723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (21521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p21521 .nil))))) (by decide +kernel)
private theorem p60761 : Nat.Prime 60761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p109369801 : Nat.Prime 109369801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (60761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p60761 .nil)))) (by decide +kernel)
private theorem row2613 : Covered 2613 2614 :=
  one (certified_pair (j:=2613) (d:=39) p109369723 p109369801 (by decide +kernel))
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p109453301 : Nat.Prime 109453301 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (11, 1), (19, 1), (5237, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p5237 .nil))))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p109453583 : Nat.Prime 109453583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (199, 1), (2311, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p199 (.cons p2311 .nil))))) (by decide +kernel)
private theorem row2614 : Covered 2614 2615 :=
  one (certified_pair (j:=2614) (d:=141) p109453301 p109453583 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p197009 : Nat.Prime 197009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1759, 1)]) (.cons p2 (.cons p7 (.cons p1759 .nil))) (by decide +kernel)
private theorem p54768503 : Nat.Prime 54768503 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (197009, 1)]) (.cons p2 (.cons p139 (.cons p197009 .nil))) (by decide +kernel)
private theorem p109537007 : Nat.Prime 109537007 :=
  certified_prime (a:=5) (f:=[(2, 1), (54768503, 1)]) (.cons p2 (.cons p54768503 .nil)) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p109537301 : Nat.Prime 109537301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (877, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p877 (.cons p1249 .nil)))) (by decide +kernel)
private theorem row2615 : Covered 2615 2616 :=
  one (certified_pair (j:=2615) (d:=147) p109537007 p109537301 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p128663 : Nat.Prime 128663 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2797, 1)]) (.cons p2 (.cons p23 (.cons p2797 .nil))) (by decide +kernel)
private theorem p109620877 : Nat.Prime 109620877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (128663, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p128663 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p109620919 : Nat.Prime 109620919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 2), (19, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p883 .nil))))) (by decide +kernel)
private theorem row2616 : Covered 2616 2617 :=
  one (certified_pair (j:=2616) (d:=21) p109620877 p109620919 (by decide +kernel))
private theorem p15583 : Nat.Prime 15583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5485217 : Nat.Prime 5485217 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (15583, 1)]) (.cons p2 (.cons p11 (.cons p15583 .nil))) (by decide +kernel)
private theorem p109704341 : Nat.Prime 109704341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5485217, 1)]) (.cons p2 (.cons p5 (.cons p5485217 .nil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p349379 : Nat.Prime 349379 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (2393, 1)]) (.cons p2 (.cons p73 (.cons p2393 .nil))) (by decide +kernel)
private theorem p109705007 : Nat.Prime 109705007 :=
  certified_prime (a:=5) (f:=[(2, 1), (157, 1), (349379, 1)]) (.cons p2 (.cons p157 (.cons p349379 .nil))) (by decide +kernel)
private theorem row2617 : Covered 2617 2618 :=
  one (certified_pair (j:=2617) (d:=333) p109704341 p109705007 (by decide +kernel))
private theorem p169951 : Nat.Prime 169951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 .nil))))) (by decide +kernel)
private theorem p109788347 : Nat.Prime 109788347 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (169951, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p169951 .nil)))) (by decide +kernel)
private theorem p109788617 : Nat.Prime 109788617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (47, 1), (59, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p59 (.cons p101 .nil))))) (by decide +kernel)
private theorem row2618 : Covered 2618 2619 :=
  one (certified_pair (j:=2618) (d:=135) p109788347 p109788617 (by decide +kernel))
private theorem p915601 : Nat.Prime 915601 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p109 .nil))))) (by decide +kernel)
private theorem p109872121 : Nat.Prime 109872121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (915601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p915601 .nil)))) (by decide +kernel)
private theorem p57047 : Nat.Prime 57047 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (2593, 1)]) (.cons p2 (.cons p11 (.cons p2593 .nil))) (by decide +kernel)
private theorem p109872523 : Nat.Prime 109872523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (107, 1), (57047, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p57047 .nil)))) (by decide +kernel)
private theorem row2619 : Covered 2619 2620 :=
  one (certified_pair (j:=2619) (d:=201) p109872121 p109872523 (by decide +kernel))
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p105727 : Nat.Prime 105727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (67, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p263 .nil)))) (by decide +kernel)
private theorem p4229081 : Nat.Prime 4229081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (105727, 1)]) (.cons p2 (.cons p5 (.cons p105727 .nil))) (by decide +kernel)
private theorem p109956107 : Nat.Prime 109956107 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (4229081, 1)]) (.cons p2 (.cons p13 (.cons p4229081 .nil))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p109956281 : Nat.Prime 109956281 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (7, 1), (71, 1), (5531, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p5531 .nil))))) (by decide +kernel)
private theorem row2620 : Covered 2620 2621 :=
  one (certified_pair (j:=2620) (d:=87) p109956107 p109956281 (by decide +kernel))
private theorem p44371 : Nat.Prime 44371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p13755011 : Nat.Prime 13755011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (44371, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p44371 .nil)))) (by decide +kernel)
private theorem p110040089 : Nat.Prime 110040089 :=
  certified_prime (a:=3) (f:=[(2, 3), (13755011, 1)]) (.cons p2 (.cons p13755011 .nil)) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p49523 : Nat.Prime 49523 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2251, 1)]) (.cons p2 (.cons p11 (.cons p2251 .nil))) (by decide +kernel)
private theorem p110040107 : Nat.Prime 110040107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (101, 1), (49523, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p49523 .nil)))) (by decide +kernel)
private theorem row2621 : Covered 2621 2622 :=
  one (certified_pair (j:=2621) (d:=9) p110040089 p110040107 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p223829 : Nat.Prime 223829 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (5087, 1)]) (.cons p2 (.cons p11 (.cons p5087 .nil))) (by decide +kernel)
private theorem p110123869 : Nat.Prime 110123869 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (41, 1), (223829, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p223829 .nil)))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p110124199 : Nat.Prime 110124199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 7), (17, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1481 .nil)))) (by decide +kernel)
private theorem row2622 : Covered 2622 2623 :=
  one (certified_pair (j:=2622) (d:=165) p110123869 p110124199 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p110207987 : Nat.Prime 110207987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2447, 1), (3217, 1)]) (.cons p2 (.cons p7 (.cons p2447 (.cons p3217 .nil)))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p110208017 : Nat.Prime 110208017 :=
  certified_prime (a:=3) (f:=[(2, 4), (733, 1), (9397, 1)]) (.cons p2 (.cons p733 (.cons p9397 .nil))) (by decide +kernel)
private theorem row2623 : Covered 2623 2624 :=
  one (certified_pair (j:=2623) (d:=15) p110207987 p110208017 (by decide +kernel))
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p110291771 : Nat.Prime 110291771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (199, 1), (2917, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p199 (.cons p2917 .nil))))) (by decide +kernel)
private theorem p110292233 : Nat.Prime 110292233 :=
  certified_prime (a:=3) (f:=[(2, 3), (211, 1), (223, 1), (293, 1)]) (.cons p2 (.cons p211 (.cons p223 (.cons p293 .nil)))) (by decide +kernel)
private theorem row2624 : Covered 2624 2625 :=
  one (certified_pair (j:=2624) (d:=231) p110291771 p110292233 (by decide +kernel))
private theorem p110376031 : Nat.Prime 110376031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (293, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p293 (.cons p433 .nil)))))) (by decide +kernel)
private theorem p110376037 : Nat.Prime 110376037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (17, 2), (103, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 .nil)))) (by decide +kernel)
private theorem row2625 : Covered 2625 2626 :=
  one (certified_pair (j:=2625) (d:=3) p110376031 p110376037 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p55230041 : Nat.Prime 55230041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (251, 1), (5501, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p5501 .nil)))) (by decide +kernel)
private theorem p110460083 : Nat.Prime 110460083 :=
  certified_prime (a:=2) (f:=[(2, 1), (55230041, 1)]) (.cons p2 (.cons p55230041 .nil)) (by decide +kernel)
private theorem p140893 : Nat.Prime 140893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p199 .nil)))) (by decide +kernel)
private theorem p110460113 : Nat.Prime 110460113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (140893, 1)]) (.cons p2 (.cons p7 (.cons p140893 .nil))) (by decide +kernel)
private theorem row2626 : Covered 2626 2627 :=
  one (certified_pair (j:=2626) (d:=15) p110460083 p110460113 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p110543981 : Nat.Prime 110543981 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (23, 1), (167, 1), (1439, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p167 (.cons p1439 .nil))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p133831 : Nat.Prime 133831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p110544407 : Nat.Prime 110544407 :=
  certified_prime (a:=15) (f:=[(2, 1), (7, 1), (59, 1), (133831, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p133831 .nil)))) (by decide +kernel)
private theorem row2627 : Covered 2627 2628 :=
  one (certified_pair (j:=2627) (d:=213) p110543981 p110544407 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11789 : Nat.Prime 11789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p421 .nil))) (by decide +kernel)
private theorem p110627977 : Nat.Prime 110627977 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (23, 1), (11789, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p11789 .nil))))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p110628667 : Nat.Prime 110628667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 6), (23, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3299 .nil)))) (by decide +kernel)
private theorem row2628 : Covered 2628 2629 :=
  one (certified_pair (j:=2628) (d:=345) p110627977 p110628667 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p110712353 : Nat.Prime 110712353 :=
  certified_prime (a:=3) (f:=[(2, 5), (1601, 1), (2161, 1)]) (.cons p2 (.cons p1601 (.cons p2161 .nil))) (by decide +kernel)
private theorem p61507 : Nat.Prime 61507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11071261 : Nat.Prime 11071261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (61507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61507 .nil)))) (by decide +kernel)
private theorem p110712611 : Nat.Prime 110712611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11071261, 1)]) (.cons p2 (.cons p5 (.cons p11071261 .nil))) (by decide +kernel)
private theorem row2629 : Covered 2629 2630 :=
  one (certified_pair (j:=2629) (d:=129) p110712353 p110712611 (by decide +kernel))
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p110796131 : Nat.Prime 110796131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (61, 1), (4909, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 (.cons p4909 .nil))))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p32359 : Nat.Prime 32359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5393, 1)]) (.cons p2 (.cons p3 (.cons p5393 .nil))) (by decide +kernel)
private theorem p110797217 : Nat.Prime 110797217 :=
  certified_prime (a:=3) (f:=[(2, 5), (107, 1), (32359, 1)]) (.cons p2 (.cons p107 (.cons p32359 .nil))) (by decide +kernel)
private theorem row2630 : Covered 2630 2631 :=
  one (certified_pair (j:=2630) (d:=543) p110796131 p110797217 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p110880373 : Nat.Prime 110880373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1097, 1), (8423, 1)]) (.cons p2 (.cons p3 (.cons p1097 (.cons p8423 .nil)))) (by decide +kernel)
private theorem p118463 : Nat.Prime 118463 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (971, 1)]) (.cons p2 (.cons p61 (.cons p971 .nil))) (by decide +kernel)
private theorem p3080039 : Nat.Prime 3080039 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (118463, 1)]) (.cons p2 (.cons p13 (.cons p118463 .nil))) (by decide +kernel)
private theorem p6160079 : Nat.Prime 6160079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3080039, 1)]) (.cons p2 (.cons p3080039 .nil)) (by decide +kernel)
private theorem p110881423 : Nat.Prime 110881423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (6160079, 1)]) (.cons p2 (.cons p3 (.cons p6160079 .nil))) (by decide +kernel)
private theorem row2631 : Covered 2631 2632 :=
  one (certified_pair (j:=2631) (d:=525) p110880373 p110881423 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p26171 : Nat.Prime 26171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2617, 1)]) (.cons p2 (.cons p5 (.cons p2617 .nil))) (by decide +kernel)
private theorem p5548253 : Nat.Prime 5548253 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (26171, 1)]) (.cons p2 (.cons p53 (.cons p26171 .nil))) (by decide +kernel)
private theorem p110965061 : Nat.Prime 110965061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5548253, 1)]) (.cons p2 (.cons p5 (.cons p5548253 .nil))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p35543 : Nat.Prime 35543 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1367, 1)]) (.cons p2 (.cons p13 (.cons p1367 .nil))) (by decide +kernel)
private theorem p110965247 : Nat.Prime 110965247 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (223, 1), (35543, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p35543 .nil)))) (by decide +kernel)
private theorem row2632 : Covered 2632 2633 :=
  one (certified_pair (j:=2632) (d:=93) p110965061 p110965247 (by decide +kernel))
private theorem p111049403 : Nat.Prime 111049403 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1), (149, 2)]) (.cons p2 (.cons p41 (.cons p61 (.cons p149 .nil)))) (by decide +kernel)
private theorem p28621 : Nat.Prime 28621 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 3), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p111049481 : Nat.Prime 111049481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (97, 1), (28621, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p28621 .nil)))) (by decide +kernel)
private theorem row2633 : Covered 2633 2634 :=
  one (certified_pair (j:=2633) (d:=39) p111049403 p111049481 (by decide +kernel))
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p25373 : Nat.Prime 25373 :=
  certified_prime (a:=2) (f:=[(2, 2), (6343, 1)]) (.cons p2 (.cons p6343 .nil)) (by decide +kernel)
private theorem p111133741 : Nat.Prime 111133741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (73, 1), (25373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p25373 .nil))))) (by decide +kernel)
private theorem p686011 : Nat.Prime 686011 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1759 .nil))))) (by decide +kernel)
private theorem p111133783 : Nat.Prime 111133783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (686011, 1)]) (.cons p2 (.cons p3 (.cons p686011 .nil))) (by decide +kernel)
private theorem row2634 : Covered 2634 2635 :=
  one (certified_pair (j:=2634) (d:=21) p111133741 p111133783 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p6951121 : Nat.Prime 6951121 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (2633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2633 .nil))))) (by decide +kernel)
private theorem p111217937 : Nat.Prime 111217937 :=
  certified_prime (a:=3) (f:=[(2, 4), (6951121, 1)]) (.cons p2 (.cons p6951121 .nil)) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p35533 : Nat.Prime 35533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p111218291 : Nat.Prime 111218291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (313, 1), (35533, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p35533 .nil)))) (by decide +kernel)
private theorem row2635 : Covered 2635 2636 :=
  one (certified_pair (j:=2635) (d:=177) p111217937 p111218291 (by decide +kernel))
private theorem p166619 : Nat.Prime 166619 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (367, 1)]) (.cons p2 (.cons p227 (.cons p367 .nil))) (by decide +kernel)
private theorem p111301493 : Nat.Prime 111301493 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (166619, 1)]) (.cons p2 (.cons p167 (.cons p166619 .nil))) (by decide +kernel)
private theorem p55651751 : Nat.Prime 55651751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 3), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p111303503 : Nat.Prime 111303503 :=
  certified_prime (a:=5) (f:=[(2, 1), (55651751, 1)]) (.cons p2 (.cons p55651751 .nil)) (by decide +kernel)
private theorem row2636 : Covered 2636 2637 :=
  one (certified_pair (j:=2636) (d:=1005) p111301493 p111303503 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p111386719 : Nat.Prime 111386719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1153, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p1789 .nil)))) (by decide +kernel)
private theorem p110503 : Nat.Prime 110503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p877 .nil)))) (by decide +kernel)
private theorem p1326037 : Nat.Prime 1326037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (110503, 1)]) (.cons p2 (.cons p3 (.cons p110503 .nil))) (by decide +kernel)
private theorem p111387109 : Nat.Prime 111387109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (1326037, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1326037 .nil)))) (by decide +kernel)
private theorem row2637 : Covered 2637 2638 :=
  one (certified_pair (j:=2637) (d:=195) p111386719 p111387109 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p68219 : Nat.Prime 68219 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1483, 1)]) (.cons p2 (.cons p23 (.cons p1483 .nil))) (by decide +kernel)
private theorem p111469847 : Nat.Prime 111469847 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (43, 1), (68219, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p68219 .nil)))) (by decide +kernel)
private theorem p204913 : Nat.Prime 204913 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p819653 : Nat.Prime 819653 :=
  certified_prime (a:=2) (f:=[(2, 2), (204913, 1)]) (.cons p2 (.cons p204913 .nil)) (by decide +kernel)
private theorem p1639307 : Nat.Prime 1639307 :=
  certified_prime (a:=2) (f:=[(2, 1), (819653, 1)]) (.cons p2 (.cons p819653 .nil)) (by decide +kernel)
private theorem p111472877 : Nat.Prime 111472877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1639307, 1)]) (.cons p2 (.cons p17 (.cons p1639307 .nil))) (by decide +kernel)
private theorem row2638 : Covered 2638 2639 :=
  one (certified_pair (j:=2638) (d:=1515) p111469847 p111472877 (by decide +kernel))
private theorem p111555671 : Nat.Prime 111555671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (31, 1), (41, 1), (67, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p41 (.cons p67 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p27889003 : Nat.Prime 27889003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (241, 1), (2143, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p2143 .nil)))) (by decide +kernel)
private theorem p111556013 : Nat.Prime 111556013 :=
  certified_prime (a:=2) (f:=[(2, 2), (27889003, 1)]) (.cons p2 (.cons p27889003 .nil)) (by decide +kernel)
private theorem row2639 : Covered 2639 2640 :=
  one (certified_pair (j:=2639) (d:=171) p111555671 p111556013 (by decide +kernel))
private theorem p15649 : Nat.Prime 15649 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p111639967 : Nat.Prime 111639967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (41, 1), (15649, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p15649 .nil))))) (by decide +kernel)
private theorem p34457 : Nat.Prime 34457 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (73, 1)]) (.cons p2 (.cons p59 (.cons p73 .nil))) (by decide +kernel)
private theorem p1860679 : Nat.Prime 1860679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (34457, 1)]) (.cons p2 (.cons p3 (.cons p34457 .nil))) (by decide +kernel)
private theorem p111640741 : Nat.Prime 111640741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1860679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1860679 .nil)))) (by decide +kernel)
private theorem row2640 : Covered 2640 2641 :=
  one (certified_pair (j:=2640) (d:=387) p111639967 p111640741 (by decide +kernel))
private theorem p111724439 : Nat.Prime 111724439 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (163, 1), (173, 1), (283, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p173 (.cons p283 .nil))))) (by decide +kernel)
private theorem p156041 : Nat.Prime 156041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (47, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p83 .nil)))) (by decide +kernel)
private theorem p111725357 : Nat.Prime 111725357 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (156041, 1)]) (.cons p2 (.cons p179 (.cons p156041 .nil))) (by decide +kernel)
private theorem row2641 : Covered 2641 2642 :=
  one (certified_pair (j:=2641) (d:=459) p111724439 p111725357 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p8147 : Nat.Prime 8147 :=
  certified_prime (a:=2) (f:=[(2, 1), (4073, 1)]) (.cons p2 (.cons p4073 .nil)) (by decide +kernel)
private theorem p111809429 : Nat.Prime 111809429 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (73, 1), (8147, 1)]) (.cons p2 (.cons p47 (.cons p73 (.cons p8147 .nil)))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p61637 : Nat.Prime 61637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (811, 1)]) (.cons p2 (.cons p19 (.cons p811 .nil))) (by decide +kernel)
private theorem p111809519 : Nat.Prime 111809519 :=
  certified_prime (a:=29) (f:=[(2, 1), (907, 1), (61637, 1)]) (.cons p2 (.cons p907 (.cons p61637 .nil))) (by decide +kernel)
private theorem row2642 : Covered 2642 2643 :=
  one (certified_pair (j:=2642) (d:=45) p111809429 p111809519 (by decide +kernel))
private theorem p236063 : Nat.Prime 236063 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (53, 1), (131, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p131 .nil)))) (by decide +kernel)
private theorem p111893863 : Nat.Prime 111893863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (236063, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p236063 .nil)))) (by decide +kernel)
private theorem p17761 : Nat.Prime 17761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p111894301 : Nat.Prime 111894301 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (17761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17761 .nil))))) (by decide +kernel)
private theorem row2643 : Covered 2643 2644 :=
  one (certified_pair (j:=2643) (d:=219) p111893863 p111894301 (by decide +kernel))
private theorem p999809 : Nat.Prime 999809 :=
  certified_prime (a:=3) (f:=[(2, 7), (73, 1), (107, 1)]) (.cons p2 (.cons p73 (.cons p107 .nil))) (by decide +kernel)
private theorem p13997327 : Nat.Prime 13997327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (999809, 1)]) (.cons p2 (.cons p7 (.cons p999809 .nil))) (by decide +kernel)
private theorem p111978617 : Nat.Prime 111978617 :=
  certified_prime (a:=3) (f:=[(2, 3), (13997327, 1)]) (.cons p2 (.cons p13997327 .nil)) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p206603 : Nat.Prime 206603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (9391, 1)]) (.cons p2 (.cons p11 (.cons p9391 .nil))) (by decide +kernel)
private theorem p111978827 : Nat.Prime 111978827 :=
  certified_prime (a:=2) (f:=[(2, 1), (271, 1), (206603, 1)]) (.cons p2 (.cons p271 (.cons p206603 .nil))) (by decide +kernel)
private theorem row2644 : Covered 2644 2645 :=
  one (certified_pair (j:=2644) (d:=105) p111978617 p111978827 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p34759 : Nat.Prime 34759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p1807469 : Nat.Prime 1807469 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (34759, 1)]) (.cons p2 (.cons p13 (.cons p34759 .nil))) (by decide +kernel)
private theorem p112063079 : Nat.Prime 112063079 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (1807469, 1)]) (.cons p2 (.cons p31 (.cons p1807469 .nil))) (by decide +kernel)
private theorem p4669321 : Nat.Prime 4669321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (167, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p233 .nil))))) (by decide +kernel)
private theorem p28015927 : Nat.Prime 28015927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4669321, 1)]) (.cons p2 (.cons p3 (.cons p4669321 .nil))) (by decide +kernel)
private theorem p112063709 : Nat.Prime 112063709 :=
  certified_prime (a:=2) (f:=[(2, 2), (28015927, 1)]) (.cons p2 (.cons p28015927 .nil)) (by decide +kernel)
private theorem row2645 : Covered 2645 2646 :=
  one (certified_pair (j:=2645) (d:=315) p112063079 p112063709 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p445031 : Nat.Prime 445031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (191, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p233 .nil)))) (by decide +kernel)
private theorem p112147813 : Nat.Prime 112147813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (445031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p445031 .nil)))) (by decide +kernel)
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p18691397 : Nat.Prime 18691397 :=
  certified_prime (a:=2) (f:=[(2, 2), (521, 1), (8969, 1)]) (.cons p2 (.cons p521 (.cons p8969 .nil))) (by decide +kernel)
private theorem p112148383 : Nat.Prime 112148383 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (18691397, 1)]) (.cons p2 (.cons p3 (.cons p18691397 .nil))) (by decide +kernel)
private theorem row2646 : Covered 2646 2647 :=
  one (certified_pair (j:=2646) (d:=285) p112147813 p112148383 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p738373 : Nat.Prime 738373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p56116349 : Nat.Prime 56116349 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (738373, 1)]) (.cons p2 (.cons p19 (.cons p738373 .nil))) (by decide +kernel)
private theorem p112232699 : Nat.Prime 112232699 :=
  certified_prime (a:=2) (f:=[(2, 1), (56116349, 1)]) (.cons p2 (.cons p56116349 .nil)) (by decide +kernel)
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p14029121 : Nat.Prime 14029121 :=
  certified_prime (a:=11) (f:=[(2, 6), (5, 1), (7, 1), (6263, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6263 .nil)))) (by decide +kernel)
private theorem p112232969 : Nat.Prime 112232969 :=
  certified_prime (a:=3) (f:=[(2, 3), (14029121, 1)]) (.cons p2 (.cons p14029121 .nil)) (by decide +kernel)
private theorem row2647 : Covered 2647 2648 :=
  one (certified_pair (j:=2647) (d:=135) p112232699 p112232969 (by decide +kernel))
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p379451 : Nat.Prime 379451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7589, 1)]) (.cons p2 (.cons p5 (.cons p7589 .nil))) (by decide +kernel)
private theorem p112317497 : Nat.Prime 112317497 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (379451, 1)]) (.cons p2 (.cons p37 (.cons p379451 .nil))) (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 :=
  certified_prime (a:=3) (f:=[(2, 5), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p112317707 : Nat.Prime 112317707 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (113, 1), (9377, 1)]) (.cons p2 (.cons p53 (.cons p113 (.cons p9377 .nil)))) (by decide +kernel)
private theorem row2648 : Covered 2648 2649 :=
  one (certified_pair (j:=2648) (d:=105) p112317497 p112317707 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p1170857 : Nat.Prime 1170857 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (7703, 1)]) (.cons p2 (.cons p19 (.cons p7703 .nil))) (by decide +kernel)
private theorem p112402273 : Nat.Prime 112402273 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (1170857, 1)]) (.cons p2 (.cons p3 (.cons p1170857 .nil))) (by decide +kernel)
private theorem p312229 : Nat.Prime 312229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1248917 : Nat.Prime 1248917 :=
  certified_prime (a:=2) (f:=[(2, 2), (312229, 1)]) (.cons p2 (.cons p312229 .nil)) (by decide +kernel)
private theorem p112402531 : Nat.Prime 112402531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (1248917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1248917 .nil)))) (by decide +kernel)
private theorem row2649 : Covered 2649 2650 :=
  one (certified_pair (j:=2649) (d:=129) p112402273 p112402531 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4017367 : Nat.Prime 4017367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (83, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p2689 .nil)))) (by decide +kernel)
private theorem p112486277 : Nat.Prime 112486277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4017367, 1)]) (.cons p2 (.cons p7 (.cons p4017367 .nil))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p267829 : Nat.Prime 267829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (11, 1), (2029, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2029 .nil)))) (by decide +kernel)
private theorem p11248819 : Nat.Prime 11248819 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (267829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p267829 .nil)))) (by decide +kernel)
private theorem p112488191 : Nat.Prime 112488191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11248819, 1)]) (.cons p2 (.cons p5 (.cons p11248819 .nil))) (by decide +kernel)
private theorem row2650 : Covered 2650 2651 :=
  one (certified_pair (j:=2650) (d:=957) p112486277 p112488191 (by decide +kernel))
private theorem p112571999 : Nat.Prime 112571999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (79, 1), (487, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p79 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p9511 : Nat.Prime 9511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 .nil)))) (by decide +kernel)
private theorem p112572197 : Nat.Prime 112572197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (269, 1), (9511, 1)]) (.cons p2 (.cons p11 (.cons p269 (.cons p9511 .nil)))) (by decide +kernel)
private theorem row2651 : Covered 2651 2652 :=
  one (certified_pair (j:=2651) (d:=99) p112571999 p112572197 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p46133 : Nat.Prime 46133 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (607, 1)]) (.cons p2 (.cons p19 (.cons p607 .nil))) (by decide +kernel)
private theorem p112656787 : Nat.Prime 112656787 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (46133, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p46133 .nil))))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p112657201 : Nat.Prime 112657201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (269, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p349 .nil))))) (by decide +kernel)
private theorem row2652 : Covered 2652 2653 :=
  one (certified_pair (j:=2652) (d:=207) p112656787 p112657201 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p13669 : Nat.Prime 13669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p112741913 : Nat.Prime 112741913 :=
  certified_prime (a:=3) (f:=[(2, 3), (1031, 1), (13669, 1)]) (.cons p2 (.cons p1031 (.cons p13669 .nil))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p22063 : Nat.Prime 22063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p3677 .nil))) (by decide +kernel)
private theorem p112741931 : Nat.Prime 112741931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (73, 1), (22063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p22063 .nil))))) (by decide +kernel)
private theorem row2653 : Covered 2653 2654 :=
  one (certified_pair (j:=2653) (d:=9) p112741913 p112741931 (by decide +kernel))
private theorem p3525833 : Nat.Prime 3525833 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1), (3217, 1)]) (.cons p2 (.cons p137 (.cons p3217 .nil))) (by decide +kernel)
private theorem p112826657 : Nat.Prime 112826657 :=
  certified_prime (a:=3) (f:=[(2, 5), (3525833, 1)]) (.cons p2 (.cons p3525833 .nil)) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p16447 : Nat.Prime 16447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p2741 .nil))) (by decide +kernel)
private theorem p164471 : Nat.Prime 164471 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (16447, 1)]) (.cons p2 (.cons p5 (.cons p16447 .nil))) (by decide +kernel)
private theorem p112827107 : Nat.Prime 112827107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (164471, 1)]) (.cons p2 (.cons p7 (.cons p164471 .nil))) (by decide +kernel)
private theorem row2654 : Covered 2654 2655 :=
  one (certified_pair (j:=2654) (d:=225) p112826657 p112827107 (by decide +kernel))
private theorem p36541 : Nat.Prime 36541 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p112911691 : Nat.Prime 112911691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (103, 1), (36541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p36541 .nil))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p112912057 : Nat.Prime 112912057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 4), (163, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1069 .nil)))) (by decide +kernel)
private theorem row2655 : Covered 2655 2656 :=
  one (certified_pair (j:=2655) (d:=183) p112911691 p112912057 (by decide +kernel))
private theorem p2173009 : Nat.Prime 2173009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p112996469 : Nat.Prime 112996469 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2173009, 1)]) (.cons p2 (.cons p13 (.cons p2173009 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p31723 : Nat.Prime 31723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p311 .nil)))) (by decide +kernel)
private theorem p112997327 : Nat.Prime 112997327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (137, 1), (31723, 1)]) (.cons p2 (.cons p13 (.cons p137 (.cons p31723 .nil)))) (by decide +kernel)
private theorem row2656 : Covered 2656 2657 :=
  one (certified_pair (j:=2656) (d:=429) p112996469 p112997327 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p41513 : Nat.Prime 41513 :=
  certified_prime (a:=3) (f:=[(2, 3), (5189, 1)]) (.cons p2 (.cons p5189 .nil)) (by decide +kernel)
private theorem p249079 : Nat.Prime 249079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41513, 1)]) (.cons p2 (.cons p3 (.cons p41513 .nil))) (by decide +kernel)
private theorem p113081867 : Nat.Prime 113081867 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (249079, 1)]) (.cons p2 (.cons p227 (.cons p249079 .nil))) (by decide +kernel)
private theorem p2827051 : Nat.Prime 2827051 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 2), (47, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p401 .nil))))) (by decide +kernel)
private theorem p113082041 : Nat.Prime 113082041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (2827051, 1)]) (.cons p2 (.cons p5 (.cons p2827051 .nil))) (by decide +kernel)
private theorem row2657 : Covered 2657 2658 :=
  one (certified_pair (j:=2657) (d:=87) p113081867 p113082041 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p113166973 : Nat.Prime 113166973 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1471, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p1471 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p113167111 : Nat.Prime 113167111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (347, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p347 (.cons p1553 .nil)))))) (by decide +kernel)
private theorem row2658 : Covered 2658 2659 :=
  one (certified_pair (j:=2658) (d:=69) p113166973 p113167111 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p113251997 : Nat.Prime 113251997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (127, 1), (1559, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p127 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p113252327 : Nat.Prime 113252327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (593, 1), (8681, 1)]) (.cons p2 (.cons p11 (.cons p593 (.cons p8681 .nil)))) (by decide +kernel)
private theorem row2659 : Covered 2659 2660 :=
  one (certified_pair (j:=2659) (d:=165) p113251997 p113252327 (by decide +kernel))
private theorem p22067 : Nat.Prime 22067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p132403 : Nat.Prime 132403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (22067, 1)]) (.cons p2 (.cons p3 (.cons p22067 .nil))) (by decide +kernel)
private theorem p113336969 : Nat.Prime 113336969 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1), (132403, 1)]) (.cons p2 (.cons p107 (.cons p132403 .nil))) (by decide +kernel)
private theorem p8095547 : Nat.Prime 8095547 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 2), (317, 1)]) (.cons p2 (.cons p113 (.cons p317 .nil))) (by decide +kernel)
private theorem p113337659 : Nat.Prime 113337659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8095547, 1)]) (.cons p2 (.cons p7 (.cons p8095547 .nil))) (by decide +kernel)
private theorem row2660 : Covered 2660 2661 :=
  one (certified_pair (j:=2660) (d:=345) p113336969 p113337659 (by decide +kernel))
private theorem p89591 : Nat.Prime 89591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p113422207 : Nat.Prime 113422207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (211, 1), (89591, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p89591 .nil)))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p113422789 : Nat.Prime 113422789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (449, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p2339 .nil)))) (by decide +kernel)
private theorem row2661 : Covered 2661 2662 :=
  one (certified_pair (j:=2661) (d:=291) p113422207 p113422789 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p113507441 : Nat.Prime 113507441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (577, 1), (2459, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p112831 : Nat.Prime 112831 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3761 .nil)))) (by decide +kernel)
private theorem p113507987 : Nat.Prime 113507987 :=
  certified_prime (a:=2) (f:=[(2, 1), (503, 1), (112831, 1)]) (.cons p2 (.cons p503 (.cons p112831 .nil))) (by decide +kernel)
private theorem row2662 : Covered 2662 2663 :=
  one (certified_pair (j:=2662) (d:=273) p113507441 p113507987 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p141991 : Nat.Prime 141991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4733 .nil)))) (by decide +kernel)
private theorem p1419911 : Nat.Prime 1419911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (141991, 1)]) (.cons p2 (.cons p5 (.cons p141991 .nil))) (by decide +kernel)
private theorem p113592881 : Nat.Prime 113592881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1419911, 1)]) (.cons p2 (.cons p5 (.cons p1419911 .nil))) (by decide +kernel)
private theorem p113593043 : Nat.Prime 113593043 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (71, 1), (109, 1), (179, 1)]) (.cons p2 (.cons p41 (.cons p71 (.cons p109 (.cons p179 .nil))))) (by decide +kernel)
private theorem row2663 : Covered 2663 2664 :=
  one (certified_pair (j:=2663) (d:=81) p113592881 p113593043 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p18946307 : Nat.Prime 18946307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (457, 1), (1091, 1)]) (.cons p2 (.cons p19 (.cons p457 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p113677843 : Nat.Prime 113677843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (18946307, 1)]) (.cons p2 (.cons p3 (.cons p18946307 .nil))) (by decide +kernel)
private theorem p113678641 : Nat.Prime 113678641 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1), (53, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p331 .nil))))) (by decide +kernel)
private theorem row2664 : Covered 2664 2665 :=
  one (certified_pair (j:=2664) (d:=399) p113677843 p113678641 (by decide +kernel))
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p91303 : Nat.Prime 91303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15217, 1)]) (.cons p2 (.cons p3 (.cons p15217 .nil))) (by decide +kernel)
private theorem p113763539 : Nat.Prime 113763539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (89, 1), (91303, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p91303 .nil)))) (by decide +kernel)
private theorem p113763569 : Nat.Prime 113763569 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1), (181, 1), (241, 1)]) (.cons p2 (.cons p163 (.cons p181 (.cons p241 .nil)))) (by decide +kernel)
private theorem row2665 : Covered 2665 2666 :=
  one (certified_pair (j:=2665) (d:=15) p113763539 p113763569 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p113848793 : Nat.Prime 113848793 :=
  certified_prime (a:=3) (f:=[(2, 3), (2377, 1), (5987, 1)]) (.cons p2 (.cons p2377 (.cons p5987 .nil))) (by decide +kernel)
private theorem p56924501 : Nat.Prime 56924501 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 3), (17, 1), (37, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p181 .nil))))) (by decide +kernel)
private theorem p113849003 : Nat.Prime 113849003 :=
  certified_prime (a:=2) (f:=[(2, 1), (56924501, 1)]) (.cons p2 (.cons p56924501 .nil)) (by decide +kernel)
private theorem row2666 : Covered 2666 2667 :=
  one (certified_pair (j:=2666) (d:=105) p113848793 p113849003 (by decide +kernel))
private theorem p791209 : Nat.Prime 791209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p113934097 : Nat.Prime 113934097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (791209, 1)]) (.cons p2 (.cons p3 (.cons p791209 .nil))) (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p113934451 : Nat.Prime 113934451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (19, 1), (5711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p5711 .nil)))))) (by decide +kernel)
private theorem row2667 : Covered 2667 2668 :=
  one (certified_pair (j:=2667) (d:=177) p113934097 p113934451 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p57009791 : Nat.Prime 57009791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1451, 1), (3929, 1)]) (.cons p2 (.cons p5 (.cons p1451 (.cons p3929 .nil)))) (by decide +kernel)
private theorem p114019583 : Nat.Prime 114019583 :=
  certified_prime (a:=5) (f:=[(2, 1), (57009791, 1)]) (.cons p2 (.cons p57009791 .nil)) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p114019781 : Nat.Prime 114019781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (131, 1), (6217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 (.cons p6217 .nil))))) (by decide +kernel)
private theorem row2668 : Covered 2668 2669 :=
  one (certified_pair (j:=2668) (d:=99) p114019583 p114019781 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p114104717 : Nat.Prime 114104717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (877, 1), (2957, 1)]) (.cons p2 (.cons p11 (.cons p877 (.cons p2957 .nil)))) (by decide +kernel)
private theorem p6967 : Nat.Prime 6967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p114105527 : Nat.Prime 114105527 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (431, 1), (6967, 1)]) (.cons p2 (.cons p19 (.cons p431 (.cons p6967 .nil)))) (by decide +kernel)
private theorem row2669 : Covered 2669 2670 :=
  one (certified_pair (j:=2669) (d:=405) p114104717 p114105527 (by decide +kernel))
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p1463981 : Nat.Prime 1463981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (10457, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10457 .nil)))) (by decide +kernel)
private theorem p114190519 : Nat.Prime 114190519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (1463981, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1463981 .nil)))) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p114190669 : Nat.Prime 114190669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (211, 1), (5011, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p5011 .nil)))) (by decide +kernel)
private theorem row2670 : Covered 2670 2671 :=
  one (certified_pair (j:=2670) (d:=75) p114190519 p114190669 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p23887 : Nat.Prime 23887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p14284427 : Nat.Prime 14284427 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (23887, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p23887 .nil)))) (by decide +kernel)
private theorem p114275417 : Nat.Prime 114275417 :=
  certified_prime (a:=3) (f:=[(2, 3), (14284427, 1)]) (.cons p2 (.cons p14284427 .nil)) (by decide +kernel)
private theorem p742057 : Nat.Prime 742057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p631 .nil)))) (by decide +kernel)
private theorem p114276779 : Nat.Prime 114276779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (742057, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p742057 .nil)))) (by decide +kernel)
private theorem row2671 : Covered 2671 2672 :=
  one (certified_pair (j:=2671) (d:=681) p114275417 p114276779 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p114361619 : Nat.Prime 114361619 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (89, 1), (5399, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p89 (.cons p5399 .nil))))) (by decide +kernel)
private theorem p7147603 : Nat.Prime 7147603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p191 .nil))))) (by decide +kernel)
private theorem p114361649 : Nat.Prime 114361649 :=
  certified_prime (a:=3) (f:=[(2, 4), (7147603, 1)]) (.cons p2 (.cons p7147603 .nil)) (by decide +kernel)
private theorem row2672 : Covered 2672 2673 :=
  one (certified_pair (j:=2672) (d:=15) p114361619 p114361649 (by decide +kernel))
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p114446743 : Nat.Prime 114446743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1471, 1), (12967, 1)]) (.cons p2 (.cons p3 (.cons p1471 (.cons p12967 .nil)))) (by decide +kernel)
private theorem p114447661 : Nat.Prime 114447661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (37, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p37 (.cons p1663 .nil)))))) (by decide +kernel)
private theorem row2673 : Covered 2673 2674 :=
  one (certified_pair (j:=2673) (d:=459) p114446743 p114447661 (by decide +kernel))
private theorem p114532793 : Nat.Prime 114532793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (179, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p661 .nil)))) (by decide +kernel)
private theorem p114532811 : Nat.Prime 114532811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (631, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p631 (.cons p2593 .nil))))) (by decide +kernel)
private theorem row2674 : Covered 2674 2675 :=
  one (certified_pair (j:=2674) (d:=9) p114532793 p114532811 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2046743 : Nat.Prime 2046743 :=
  certified_prime (a:=5) (f:=[(2, 1), (691, 1), (1481, 1)]) (.cons p2 (.cons p691 (.cons p1481 .nil))) (by decide +kernel)
private theorem p114617609 : Nat.Prime 114617609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2046743, 1)]) (.cons p2 (.cons p7 (.cons p2046743 .nil))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p191671 : Nat.Prime 191671 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 1), (6389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6389 .nil)))) (by decide +kernel)
private theorem p114619259 : Nat.Prime 114619259 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (191671, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p191671 .nil)))) (by decide +kernel)
private theorem row2675 : Covered 2675 2676 :=
  one (certified_pair (j:=2675) (d:=825) p114617609 p114619259 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p114703873 : Nat.Prime 114703873 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (53, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p14549 : Nat.Prime 14549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3637, 1)]) (.cons p2 (.cons p3637 .nil)) (by decide +kernel)
private theorem p19117387 : Nat.Prime 19117387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (73, 1), (14549, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p14549 .nil)))) (by decide +kernel)
private theorem p114704323 : Nat.Prime 114704323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19117387, 1)]) (.cons p2 (.cons p3 (.cons p19117387 .nil))) (by decide +kernel)
private theorem row2676 : Covered 2676 2677 :=
  one (certified_pair (j:=2676) (d:=225) p114703873 p114704323 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p404189 : Nat.Prime 404189 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (2731, 1)]) (.cons p2 (.cons p37 (.cons p2731 .nil))) (by decide +kernel)
private theorem p114789677 : Nat.Prime 114789677 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (404189, 1)]) (.cons p2 (.cons p71 (.cons p404189 .nil))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p310243 : Nat.Prime 310243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p114789911 : Nat.Prime 114789911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (310243, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p310243 .nil)))) (by decide +kernel)
private theorem row2677 : Covered 2677 2678 :=
  one (certified_pair (j:=2677) (d:=117) p114789677 p114789911 (by decide +kernel))
private theorem p3023039 : Nat.Prime 3023039 :=
  certified_prime (a:=13) (f:=[(2, 1), (61, 1), (71, 1), (349, 1)]) (.cons p2 (.cons p61 (.cons p71 (.cons p349 .nil)))) (by decide +kernel)
private theorem p114875483 : Nat.Prime 114875483 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (3023039, 1)]) (.cons p2 (.cons p19 (.cons p3023039 .nil))) (by decide +kernel)
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p114875561 : Nat.Prime 114875561 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (229, 1), (12541, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p12541 .nil)))) (by decide +kernel)
private theorem row2678 : Covered 2678 2679 :=
  one (certified_pair (j:=2678) (d:=39) p114875483 p114875561 (by decide +kernel))
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p19160137 : Nat.Prime 19160137 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (53, 1), (5021, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p5021 .nil)))) (by decide +kernel)
private theorem p114960823 : Nat.Prime 114960823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19160137, 1)]) (.cons p2 (.cons p3 (.cons p19160137 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p114961741 : Nat.Prime 114961741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (1093, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1093 (.cons p1753 .nil))))) (by decide +kernel)
private theorem row2679 : Covered 2679 2680 :=
  one (certified_pair (j:=2679) (d:=459) p114960823 p114961741 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p115046417 : Nat.Prime 115046417 :=
  certified_prime (a:=3) (f:=[(2, 4), (1373, 1), (5237, 1)]) (.cons p2 (.cons p1373 (.cons p5237 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p1643539 : Nat.Prime 1643539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p115047731 : Nat.Prime 115047731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1643539, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1643539 .nil)))) (by decide +kernel)
private theorem row2680 : Covered 2680 2681 :=
  one (certified_pair (j:=2680) (d:=657) p115046417 p115047731 (by decide +kernel))
private theorem p13693 : Nat.Prime 13693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p54773 : Nat.Prime 54773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13693, 1)]) (.cons p2 (.cons p13693 .nil)) (by decide +kernel)
private theorem p115132847 : Nat.Prime 115132847 :=
  certified_prime (a:=5) (f:=[(2, 1), (1051, 1), (54773, 1)]) (.cons p2 (.cons p1051 (.cons p54773 .nil))) (by decide +kernel)
private theorem p587413 : Nat.Prime 587413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p115132949 : Nat.Prime 115132949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (587413, 1)]) (.cons p2 (.cons p7 (.cons p587413 .nil))) (by decide +kernel)
private theorem row2681 : Covered 2681 2682 :=
  one (certified_pair (j:=2681) (d:=51) p115132847 p115132949 (by decide +kernel))
private theorem p115218751 : Nat.Prime 115218751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 6), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p115218757 : Nat.Prime 115218757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1789, 2)]) (.cons p2 (.cons p3 (.cons p1789 .nil))) (by decide +kernel)
private theorem row2682 : Covered 2682 2683 :=
  one (certified_pair (j:=2682) (d:=3) p115218751 p115218757 (by decide +kernel))
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8087 : Nat.Prime 8087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p311 .nil))) (by decide +kernel)
private theorem p115304447 : Nat.Prime 115304447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7129, 1), (8087, 1)]) (.cons p2 (.cons p7129 (.cons p8087 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p28826209 : Nat.Prime 28826209 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (101, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p991 .nil)))) (by decide +kernel)
private theorem p115304837 : Nat.Prime 115304837 :=
  certified_prime (a:=2) (f:=[(2, 2), (28826209, 1)]) (.cons p2 (.cons p28826209 .nil)) (by decide +kernel)
private theorem row2683 : Covered 2683 2684 :=
  one (certified_pair (j:=2683) (d:=195) p115304447 p115304837 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p27487 : Nat.Prime 27487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (509, 1)]) (.cons p2 (.cons p3 (.cons p509 .nil))) (by decide +kernel)
private theorem p115390427 : Nat.Prime 115390427 :=
  certified_prime (a:=2) (f:=[(2, 1), (2099, 1), (27487, 1)]) (.cons p2 (.cons p2099 (.cons p27487 .nil))) (by decide +kernel)
private theorem p848461 : Nat.Prime 848461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (79, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p179 .nil))))) (by decide +kernel)
private theorem p115390697 : Nat.Prime 115390697 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (848461, 1)]) (.cons p2 (.cons p17 (.cons p848461 .nil))) (by decide +kernel)
private theorem row2684 : Covered 2684 2685 :=
  one (certified_pair (j:=2684) (d:=135) p115390427 p115390697 (by decide +kernel))
private theorem p56941 : Nat.Prime 56941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p73 .nil))))) (by decide +kernel)
private theorem p115476349 : Nat.Prime 115476349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (56941, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p56941 .nil)))) (by decide +kernel)
private theorem p712819 : Nat.Prime 712819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (199, 2)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p115476679 : Nat.Prime 115476679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (712819, 1)]) (.cons p2 (.cons p3 (.cons p712819 .nil))) (by decide +kernel)
private theorem row2685 : Covered 2685 2686 :=
  one (certified_pair (j:=2685) (d:=165) p115476349 p115476679 (by decide +kernel))
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p415691 : Nat.Prime 415691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (3779, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3779 .nil)))) (by decide +kernel)
private theorem p115562099 : Nat.Prime 115562099 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (415691, 1)]) (.cons p2 (.cons p139 (.cons p415691 .nil))) (by decide +kernel)
private theorem p136277 : Nat.Prime 136277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p157 .nil)))) (by decide +kernel)
private theorem p115562897 : Nat.Prime 115562897 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (136277, 1)]) (.cons p2 (.cons p53 (.cons p136277 .nil))) (by decide +kernel)
private theorem row2686 : Covered 2686 2687 :=
  one (certified_pair (j:=2686) (d:=399) p115562099 p115562897 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p115648349 : Nat.Prime 115648349 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1019, 1), (1669, 1)]) (.cons p2 (.cons p17 (.cons p1019 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p115648679 : Nat.Prime 115648679 :=
  certified_prime (a:=11) (f:=[(2, 1), (179, 1), (211, 1), (1531, 1)]) (.cons p2 (.cons p179 (.cons p211 (.cons p1531 .nil)))) (by decide +kernel)
private theorem row2687 : Covered 2687 2688 :=
  one (certified_pair (j:=2687) (d:=165) p115648349 p115648679 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p115734523 : Nat.Prime 115734523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3271, 1), (5897, 1)]) (.cons p2 (.cons p3 (.cons p3271 (.cons p5897 .nil)))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p115734601 : Nat.Prime 115734601 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (113, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p569 .nil))))) (by decide +kernel)
private theorem row2688 : Covered 2688 2689 :=
  one (certified_pair (j:=2688) (d:=39) p115734523 p115734601 (by decide +kernel))
private theorem p39023 : Nat.Prime 39023 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (179, 1)]) (.cons p2 (.cons p109 (.cons p179 .nil))) (by decide +kernel)
private theorem p546323 : Nat.Prime 546323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (39023, 1)]) (.cons p2 (.cons p7 (.cons p39023 .nil))) (by decide +kernel)
private theorem p115820477 : Nat.Prime 115820477 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (546323, 1)]) (.cons p2 (.cons p53 (.cons p546323 .nil))) (by decide +kernel)
private theorem p71143 : Nat.Prime 71143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (71, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p167 .nil)))) (by decide +kernel)
private theorem p57910403 : Nat.Prime 57910403 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (71143, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p71143 .nil)))) (by decide +kernel)
private theorem p115820807 : Nat.Prime 115820807 :=
  certified_prime (a:=5) (f:=[(2, 1), (57910403, 1)]) (.cons p2 (.cons p57910403 .nil)) (by decide +kernel)
private theorem row2689 : Covered 2689 2690 :=
  one (certified_pair (j:=2689) (d:=165) p115820477 p115820807 (by decide +kernel))
private theorem p115906481 : Nat.Prime 115906481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (73, 1), (89, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p89 (.cons p223 .nil))))) (by decide +kernel)
private theorem p55511 : Nat.Prime 55511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1998397 : Nat.Prime 1998397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (55511, 1)]) (.cons p2 (.cons p3 (.cons p55511 .nil))) (by decide +kernel)
private theorem p115907027 : Nat.Prime 115907027 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1998397, 1)]) (.cons p2 (.cons p29 (.cons p1998397 .nil))) (by decide +kernel)
private theorem row2690 : Covered 2690 2691 :=
  one (certified_pair (j:=2690) (d:=273) p115906481 p115907027 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p115992847 : Nat.Prime 115992847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2377, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2377 (.cons p2711 .nil)))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p16411 : Nat.Prime 16411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p547 .nil)))) (by decide +kernel)
private theorem p115992949 : Nat.Prime 115992949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1), (16411, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p16411 .nil))))) (by decide +kernel)
private theorem row2691 : Covered 2691 2692 :=
  one (certified_pair (j:=2691) (d:=51) p115992847 p115992949 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p305471 : Nat.Prime 305471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (2777, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p116078981 : Nat.Prime 116078981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (305471, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p305471 .nil)))) (by decide +kernel)
private theorem p116079167 : Nat.Prime 116079167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (971, 1), (8539, 1)]) (.cons p2 (.cons p7 (.cons p971 (.cons p8539 .nil)))) (by decide +kernel)
private theorem row2692 : Covered 2692 2693 :=
  one (certified_pair (j:=2692) (d:=93) p116078981 p116079167 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p58082543 : Nat.Prime 58082543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (487, 1), (1217, 1)]) (.cons p2 (.cons p7 (.cons p487 (.cons p1217 .nil)))) (by decide +kernel)
private theorem p116165087 : Nat.Prime 116165087 :=
  certified_prime (a:=5) (f:=[(2, 1), (58082543, 1)]) (.cons p2 (.cons p58082543 .nil)) (by decide +kernel)
private theorem p592681 : Nat.Prime 592681 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p449 .nil))))) (by decide +kernel)
private theorem p116165477 : Nat.Prime 116165477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (592681, 1)]) (.cons p2 (.cons p7 (.cons p592681 .nil))) (by decide +kernel)
private theorem row2693 : Covered 2693 2694 :=
  one (certified_pair (j:=2693) (d:=195) p116165087 p116165477 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p922631 : Nat.Prime 922631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (257, 1), (359, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p359 .nil)))) (by decide +kernel)
private theorem p116251507 : Nat.Prime 116251507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (922631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p922631 .nil)))) (by decide +kernel)
private theorem p2421907 : Nat.Prime 2421907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (31, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 (.cons p449 .nil))))) (by decide +kernel)
private theorem p116251537 : Nat.Prime 116251537 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (2421907, 1)]) (.cons p2 (.cons p3 (.cons p2421907 .nil))) (by decide +kernel)
private theorem row2694 : Covered 2694 2695 :=
  one (certified_pair (j:=2694) (d:=15) p116251507 p116251537 (by decide +kernel))
private theorem p14153 : Nat.Prime 14153 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p11633767 : Nat.Prime 11633767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (137, 1), (14153, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p14153 .nil)))) (by decide +kernel)
private theorem p116337671 : Nat.Prime 116337671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11633767, 1)]) (.cons p2 (.cons p5 (.cons p11633767 .nil))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p25357 : Nat.Prime 25357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p2113 .nil))) (by decide +kernel)
private theorem p116337917 : Nat.Prime 116337917 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (37, 1), (25357, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p25357 .nil)))) (by decide +kernel)
private theorem row2695 : Covered 2695 2696 :=
  one (certified_pair (j:=2695) (d:=123) p116337671 p116337917 (by decide +kernel))
private theorem p2646001 : Nat.Prime 2646001 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 3), (5, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p58212023 : Nat.Prime 58212023 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2646001, 1)]) (.cons p2 (.cons p11 (.cons p2646001 .nil))) (by decide +kernel)
private theorem p116424047 : Nat.Prime 116424047 :=
  certified_prime (a:=5) (f:=[(2, 1), (58212023, 1)]) (.cons p2 (.cons p58212023 .nil)) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p13933 : Nat.Prime 13933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p116424149 : Nat.Prime 116424149 :=
  certified_prime (a:=2) (f:=[(2, 2), (2089, 1), (13933, 1)]) (.cons p2 (.cons p2089 (.cons p13933 .nil))) (by decide +kernel)
private theorem row2696 : Covered 2696 2697 :=
  one (certified_pair (j:=2696) (d:=51) p116424047 p116424149 (by decide +kernel))
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p116510029 : Nat.Prime 116510029 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (31, 1), (41, 1), (7639, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p7639 .nil))))) (by decide +kernel)
private theorem p413159 : Nat.Prime 413159 :=
  certified_prime (a:=13) (f:=[(2, 1), (167, 1), (1237, 1)]) (.cons p2 (.cons p167 (.cons p1237 .nil))) (by decide +kernel)
private theorem p116510839 : Nat.Prime 116510839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (413159, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p413159 .nil)))) (by decide +kernel)
private theorem row2697 : Covered 2697 2698 :=
  one (certified_pair (j:=2697) (d:=405) p116510029 p116510839 (by decide +kernel))
private theorem p23873 : Nat.Prime 23873 :=
  certified_prime (a:=3) (f:=[(2, 6), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p143239 : Nat.Prime 143239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23873, 1)]) (.cons p2 (.cons p3 (.cons p23873 .nil))) (by decide +kernel)
private theorem p116596547 : Nat.Prime 116596547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (143239, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p143239 .nil)))) (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p116597057 : Nat.Prime 116597057 :=
  certified_prime (a:=3) (f:=[(2, 6), (277, 1), (6577, 1)]) (.cons p2 (.cons p277 (.cons p6577 .nil))) (by decide +kernel)
private theorem row2698 : Covered 2698 2699 :=
  one (certified_pair (j:=2698) (d:=255) p116596547 p116597057 (by decide +kernel))
private theorem p162059 : Nat.Prime 162059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (271, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p271 .nil)))) (by decide +kernel)
private theorem p324119 : Nat.Prime 324119 :=
  certified_prime (a:=11) (f:=[(2, 1), (162059, 1)]) (.cons p2 (.cons p162059 .nil)) (by decide +kernel)
private theorem p648239 : Nat.Prime 648239 :=
  certified_prime (a:=7) (f:=[(2, 1), (324119, 1)]) (.cons p2 (.cons p324119 .nil)) (by decide +kernel)
private theorem p11668303 : Nat.Prime 11668303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (648239, 1)]) (.cons p2 (.cons p3 (.cons p648239 .nil))) (by decide +kernel)
private theorem p116683031 : Nat.Prime 116683031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11668303, 1)]) (.cons p2 (.cons p5 (.cons p11668303 .nil))) (by decide +kernel)
private theorem p74797 : Nat.Prime 74797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p271 .nil)))) (by decide +kernel)
private theorem p2243911 : Nat.Prime 2243911 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (74797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p74797 .nil)))) (by decide +kernel)
private theorem p116683373 : Nat.Prime 116683373 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2243911, 1)]) (.cons p2 (.cons p13 (.cons p2243911 .nil))) (by decide +kernel)
private theorem row2699 : Covered 2699 2700 :=
  one (certified_pair (j:=2699) (d:=171) p116683031 p116683373 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p246349 : Nat.Prime 246349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (2281, 1)]) (.cons p2 (.cons p3 (.cons p2281 .nil))) (by decide +kernel)
private theorem p116769427 : Nat.Prime 116769427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (246349, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p246349 .nil)))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p116769841 : Nat.Prime 116769841 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (4021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4021 .nil))))) (by decide +kernel)
private theorem row2700 : Covered 2700 2701 :=
  one (certified_pair (j:=2700) (d:=207) p116769427 p116769841 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p16087 : Nat.Prime 16087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p116855969 : Nat.Prime 116855969 :=
  certified_prime (a:=3) (f:=[(2, 5), (227, 1), (16087, 1)]) (.cons p2 (.cons p227 (.cons p16087 .nil))) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p990307 : Nat.Prime 990307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (6113, 1)]) (.cons p2 (.cons p3 (.cons p6113 .nil))) (by decide +kernel)
private theorem p116856227 : Nat.Prime 116856227 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (990307, 1)]) (.cons p2 (.cons p59 (.cons p990307 .nil))) (by decide +kernel)
private theorem row2701 : Covered 2701 2702 :=
  one (certified_pair (j:=2701) (d:=129) p116855969 p116856227 (by decide +kernel))
private theorem p58471169 : Nat.Prime 58471169 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (67, 1), (487, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p487 .nil)))) (by decide +kernel)
private theorem p116942339 : Nat.Prime 116942339 :=
  certified_prime (a:=2) (f:=[(2, 1), (58471169, 1)]) (.cons p2 (.cons p58471169 .nil)) (by decide +kernel)
private theorem p116942849 : Nat.Prime 116942849 :=
  certified_prime (a:=6) (f:=[(2, 11), (11, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem row2702 : Covered 2702 2703 :=
  one (certified_pair (j:=2702) (d:=255) p116942339 p116942849 (by decide +kernel))
private theorem p11057 : Nat.Prime 11057 :=
  certified_prime (a:=3) (f:=[(2, 4), (691, 1)]) (.cons p2 (.cons p691 .nil)) (by decide +kernel)
private theorem p66343 : Nat.Prime 66343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11057, 1)]) (.cons p2 (.cons p3 (.cons p11057 .nil))) (by decide +kernel)
private theorem p117029053 : Nat.Prime 117029053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (66343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p66343 .nil)))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p57367 : Nat.Prime 57367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3187, 1)]) (.cons p2 (.cons p3 (.cons p3187 .nil))) (by decide +kernel)
private theorem p229469 : Nat.Prime 229469 :=
  certified_prime (a:=2) (f:=[(2, 2), (57367, 1)]) (.cons p2 (.cons p57367 .nil)) (by decide +kernel)
private theorem p117029191 : Nat.Prime 117029191 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (229469, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p229469 .nil))))) (by decide +kernel)
private theorem row2703 : Covered 2703 2704 :=
  one (certified_pair (j:=2703) (d:=69) p117029053 p117029191 (by decide +kernel))
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p3659861 : Nat.Prime 3659861 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (31, 1), (5903, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p5903 .nil)))) (by decide +kernel)
private theorem p117115553 : Nat.Prime 117115553 :=
  certified_prime (a:=3) (f:=[(2, 5), (3659861, 1)]) (.cons p2 (.cons p3659861 .nil)) (by decide +kernel)
private theorem p117115811 : Nat.Prime 117115811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (173, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p173 (.cons p509 .nil)))))) (by decide +kernel)
private theorem row2704 : Covered 2704 2705 :=
  one (certified_pair (j:=2704) (d:=129) p117115553 p117115811 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13487 : Nat.Prime 13487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p11 (.cons p613 .nil))) (by decide +kernel)
private theorem p117202031 : Nat.Prime 117202031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (79, 1), (13487, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p79 (.cons p13487 .nil))))) (by decide +kernel)
private theorem p49831 : Nat.Prime 49831 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p151 .nil))))) (by decide +kernel)
private theorem p29300629 : Nat.Prime 29300629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (49831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p49831 .nil)))) (by decide +kernel)
private theorem p117202517 : Nat.Prime 117202517 :=
  certified_prime (a:=2) (f:=[(2, 2), (29300629, 1)]) (.cons p2 (.cons p29300629 .nil)) (by decide +kernel)
private theorem row2705 : Covered 2705 2706 :=
  one (certified_pair (j:=2705) (d:=243) p117202031 p117202517 (by decide +kernel))
private theorem p148091 : Nat.Prime 148091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p251 .nil)))) (by decide +kernel)
private theorem p296183 : Nat.Prime 296183 :=
  certified_prime (a:=5) (f:=[(2, 1), (148091, 1)]) (.cons p2 (.cons p148091 .nil)) (by decide +kernel)
private theorem p592367 : Nat.Prime 592367 :=
  certified_prime (a:=5) (f:=[(2, 1), (296183, 1)]) (.cons p2 (.cons p296183 .nil)) (by decide +kernel)
private theorem p117288667 : Nat.Prime 117288667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (592367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p592367 .nil)))) (by decide +kernel)
private theorem p117289129 : Nat.Prime 117289129 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (67, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p67 (.cons p349 .nil)))))) (by decide +kernel)
private theorem row2706 : Covered 2706 2707 :=
  one (certified_pair (j:=2706) (d:=231) p117288667 p117289129 (by decide +kernel))
private theorem p8609 : Nat.Prime 8609 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p117375107 : Nat.Prime 117375107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (401, 1), (8609, 1)]) (.cons p2 (.cons p17 (.cons p401 (.cons p8609 .nil)))) (by decide +kernel)
private theorem p117376001 : Nat.Prime 117376001 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 3), (7, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem row2707 : Covered 2707 2708 :=
  one (certified_pair (j:=2707) (d:=447) p117375107 p117376001 (by decide +kernel))
private theorem p26891 : Nat.Prime 26891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (2689, 1)]) (.cons p2 (.cons p5 (.cons p2689 .nil))) (by decide +kernel)
private theorem p53783 : Nat.Prime 53783 :=
  certified_prime (a:=5) (f:=[(2, 1), (26891, 1)]) (.cons p2 (.cons p26891 .nil)) (by decide +kernel)
private theorem p29365519 : Nat.Prime 29365519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (53783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53783 .nil))))) (by decide +kernel)
private theorem p117462077 : Nat.Prime 117462077 :=
  certified_prime (a:=2) (f:=[(2, 2), (29365519, 1)]) (.cons p2 (.cons p29365519 .nil)) (by decide +kernel)
private theorem p48259 : Nat.Prime 48259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p117462407 : Nat.Prime 117462407 :=
  certified_prime (a:=5) (f:=[(2, 1), (1217, 1), (48259, 1)]) (.cons p2 (.cons p1217 (.cons p48259 .nil))) (by decide +kernel)
private theorem row2708 : Covered 2708 2709 :=
  one (certified_pair (j:=2708) (d:=165) p117462077 p117462407 (by decide +kernel))
private theorem p19591487 : Nat.Prime 19591487 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (107, 1), (1103, 1)]) (.cons p2 (.cons p83 (.cons p107 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p117548923 : Nat.Prime 117548923 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (19591487, 1)]) (.cons p2 (.cons p3 (.cons p19591487 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p117549001 : Nat.Prime 117549001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 3), (37, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p353 .nil))))) (by decide +kernel)
private theorem row2709 : Covered 2709 2710 :=
  one (certified_pair (j:=2709) (d:=39) p117548923 p117549001 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p117635681 : Nat.Prime 117635681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (271, 1), (2713, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p2713 .nil)))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p58817873 : Nat.Prime 58817873 :=
  certified_prime (a:=3) (f:=[(2, 4), (491, 1), (7487, 1)]) (.cons p2 (.cons p491 (.cons p7487 .nil))) (by decide +kernel)
private theorem p117635747 : Nat.Prime 117635747 :=
  certified_prime (a:=2) (f:=[(2, 1), (58817873, 1)]) (.cons p2 (.cons p58817873 .nil)) (by decide +kernel)
private theorem row2710 : Covered 2710 2711 :=
  one (certified_pair (j:=2710) (d:=33) p117635681 p117635747 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p17231 : Nat.Prime 17231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1723, 1)]) (.cons p2 (.cons p5 (.cons p1723 .nil))) (by decide +kernel)
private theorem p2102183 : Nat.Prime 2102183 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (17231, 1)]) (.cons p2 (.cons p61 (.cons p17231 .nil))) (by decide +kernel)
private theorem p117722249 : Nat.Prime 117722249 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2102183, 1)]) (.cons p2 (.cons p7 (.cons p2102183 .nil))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p117722747 : Nat.Prime 117722747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1033, 1), (2999, 1)]) (.cons p2 (.cons p19 (.cons p1033 (.cons p2999 .nil)))) (by decide +kernel)
private theorem row2711 : Covered 2711 2712 :=
  one (certified_pair (j:=2711) (d:=249) p117722249 p117722747 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p117809191 : Nat.Prime 117809191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (829, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p829 (.cons p1579 .nil))))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p117809437 : Nat.Prime 117809437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (941, 1), (10433, 1)]) (.cons p2 (.cons p3 (.cons p941 (.cons p10433 .nil)))) (by decide +kernel)
private theorem row2712 : Covered 2712 2713 :=
  one (certified_pair (j:=2712) (d:=123) p117809191 p117809437 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p45767 : Nat.Prime 45767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (467, 1)]) (.cons p2 (.cons p7 (.cons p467 .nil))) (by decide +kernel)
private theorem p117895793 : Nat.Prime 117895793 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (23, 1), (45767, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p45767 .nil)))) (by decide +kernel)
private theorem p11369 : Nat.Prime 11369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p117896531 : Nat.Prime 117896531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (61, 1), (11369, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p61 (.cons p11369 .nil))))) (by decide +kernel)
private theorem row2713 : Covered 2713 2714 :=
  one (certified_pair (j:=2713) (d:=369) p117895793 p117896531 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p398591 : Nat.Prime 398591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (1733, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p117982937 : Nat.Prime 117982937 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (398591, 1)]) (.cons p2 (.cons p37 (.cons p398591 .nil))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p117983147 : Nat.Prime 117983147 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (509, 1), (5039, 1)]) (.cons p2 (.cons p23 (.cons p509 (.cons p5039 .nil)))) (by decide +kernel)
private theorem row2714 : Covered 2714 2715 :=
  one (certified_pair (j:=2714) (d:=105) p117982937 p117983147 (by decide +kernel))
private theorem p118069951 : Nat.Prime 118069951 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (547, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p547 (.cons p1439 .nil))))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p118069957 : Nat.Prime 118069957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1811, 2)]) (.cons p2 (.cons p3 (.cons p1811 .nil))) (by decide +kernel)
private theorem row2715 : Covered 2715 2716 :=
  one (certified_pair (j:=2715) (d:=3) p118069951 p118069957 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3109391 : Nat.Prime 3109391 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (239, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p118156859 : Nat.Prime 118156859 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (3109391, 1)]) (.cons p2 (.cons p19 (.cons p3109391 .nil))) (by decide +kernel)
private theorem p868801 : Nat.Prime 868801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p118156937 : Nat.Prime 118156937 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (868801, 1)]) (.cons p2 (.cons p17 (.cons p868801 .nil))) (by decide +kernel)
private theorem row2716 : Covered 2716 2717 :=
  one (certified_pair (j:=2716) (d:=39) p118156859 p118156937 (by decide +kernel))
private theorem p118243637 : Nat.Prime 118243637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (43, 1), (53, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p43 (.cons p53 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p166541 : Nat.Prime 166541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (757, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p757 .nil)))) (by decide +kernel)
private theorem p118244111 : Nat.Prime 118244111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (71, 1), (166541, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p166541 .nil)))) (by decide +kernel)
private theorem row2717 : Covered 2717 2718 :=
  one (certified_pair (j:=2717) (d:=237) p118243637 p118244111 (by decide +kernel))
private theorem p19721761 : Nat.Prime 19721761 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (181, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p227 .nil))))) (by decide +kernel)
private theorem p118330567 : Nat.Prime 118330567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19721761, 1)]) (.cons p2 (.cons p3 (.cons p19721761 .nil))) (by decide +kernel)
private theorem p118331197 : Nat.Prime 118331197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (89, 1), (101, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p101 (.cons p1097 .nil))))) (by decide +kernel)
private theorem row2718 : Covered 2718 2719 :=
  one (certified_pair (j:=2718) (d:=315) p118330567 p118331197 (by decide +kernel))
private theorem p91939 : Nat.Prime 91939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p199 .nil))))) (by decide +kernel)
private theorem p118417433 : Nat.Prime 118417433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (91939, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p91939 .nil)))) (by decide +kernel)
private theorem p14747 : Nat.Prime 14747 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (101, 1)]) (.cons p2 (.cons p73 (.cons p101 .nil))) (by decide +kernel)
private theorem p118418411 : Nat.Prime 118418411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (73, 1), (14747, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 (.cons p14747 .nil))))) (by decide +kernel)
private theorem row2719 : Covered 2719 2720 :=
  one (certified_pair (j:=2719) (d:=489) p118417433 p118418411 (by decide +kernel))
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p118504541 : Nat.Prime 118504541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (11, 1), (10993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p10993 .nil))))) (by decide +kernel)
private theorem p884369 : Nat.Prime 884369 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (1783, 1)]) (.cons p2 (.cons p31 (.cons p1783 .nil))) (by decide +kernel)
private theorem p118505447 : Nat.Prime 118505447 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (884369, 1)]) (.cons p2 (.cons p67 (.cons p884369 .nil))) (by decide +kernel)
private theorem row2720 : Covered 2720 2721 :=
  one (certified_pair (j:=2720) (d:=453) p118504541 p118505447 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p46073 : Nat.Prime 46073 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p118591903 : Nat.Prime 118591903 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (46073, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p46073 .nil))))) (by decide +kernel)
private theorem p118592293 : Nat.Prime 118592293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (223, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p223 (.cons p487 .nil)))))) (by decide +kernel)
private theorem row2721 : Covered 2721 2722 :=
  one (certified_pair (j:=2721) (d:=195) p118591903 p118592293 (by decide +kernel))
private theorem p226487 : Nat.Prime 226487 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (31, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p281 .nil)))) (by decide +kernel)
private theorem p118679189 : Nat.Prime 118679189 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (226487, 1)]) (.cons p2 (.cons p131 (.cons p226487 .nil))) (by decide +kernel)
private theorem p33889 : Nat.Prime 33889 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p353 .nil))) (by decide +kernel)
private theorem p118679279 : Nat.Prime 118679279 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (103, 1), (33889, 1)]) (.cons p2 (.cons p17 (.cons p103 (.cons p33889 .nil)))) (by decide +kernel)
private theorem row2722 : Covered 2722 2723 :=
  one (certified_pair (j:=2722) (d:=45) p118679189 p118679279 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p20807 : Nat.Prime 20807 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (103, 1)]) (.cons p2 (.cons p101 (.cons p103 .nil))) (by decide +kernel)
private theorem p118766357 : Nat.Prime 118766357 :=
  certified_prime (a:=2) (f:=[(2, 2), (1427, 1), (20807, 1)]) (.cons p2 (.cons p1427 (.cons p20807 .nil))) (by decide +kernel)
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p29691611 : Nat.Prime 29691611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 2), (17569, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17569 .nil)))) (by decide +kernel)
private theorem p59383223 : Nat.Prime 59383223 :=
  certified_prime (a:=5) (f:=[(2, 1), (29691611, 1)]) (.cons p2 (.cons p29691611 .nil)) (by decide +kernel)
private theorem p118766447 : Nat.Prime 118766447 :=
  certified_prime (a:=5) (f:=[(2, 1), (59383223, 1)]) (.cons p2 (.cons p59383223 .nil)) (by decide +kernel)
private theorem row2723 : Covered 2723 2724 :=
  one (certified_pair (j:=2723) (d:=45) p118766357 p118766447 (by decide +kernel))
private theorem p118853587 : Nat.Prime 118853587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1223, 1), (5399, 1)]) (.cons p2 (.cons p3 (.cons p1223 (.cons p5399 .nil)))) (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p118853617 : Nat.Prime 118853617 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 3), (7219, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7219 .nil)))) (by decide +kernel)
private theorem row2724 : Covered 2724 2725 :=
  one (certified_pair (j:=2724) (d:=15) p118853587 p118853617 (by decide +kernel))
private theorem p613097 : Nat.Prime 613097 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (6967, 1)]) (.cons p2 (.cons p11 (.cons p6967 .nil))) (by decide +kernel)
private theorem p118940819 : Nat.Prime 118940819 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (613097, 1)]) (.cons p2 (.cons p97 (.cons p613097 .nil))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p43987 : Nat.Prime 43987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7331, 1)]) (.cons p2 (.cons p3 (.cons p7331 .nil))) (by decide +kernel)
private theorem p118940849 : Nat.Prime 118940849 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 2), (43987, 1)]) (.cons p2 (.cons p13 (.cons p43987 .nil))) (by decide +kernel)
private theorem row2725 : Covered 2725 2726 :=
  one (certified_pair (j:=2725) (d:=15) p118940819 p118940849 (by decide +kernel))
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2052199 : Nat.Prime 2052199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (4957, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4957 .nil)))) (by decide +kernel)
private theorem p119027543 : Nat.Prime 119027543 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (2052199, 1)]) (.cons p2 (.cons p29 (.cons p2052199 .nil))) (by decide +kernel)
private theorem p17341 : Nat.Prime 17341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4959527 : Nat.Prime 4959527 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (17341, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17341 .nil)))) (by decide +kernel)
private theorem p29757163 : Nat.Prime 29757163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4959527, 1)]) (.cons p2 (.cons p3 (.cons p4959527 .nil))) (by decide +kernel)
private theorem p119028653 : Nat.Prime 119028653 :=
  certified_prime (a:=2) (f:=[(2, 2), (29757163, 1)]) (.cons p2 (.cons p29757163 .nil)) (by decide +kernel)
private theorem row2726 : Covered 2726 2727 :=
  one (certified_pair (j:=2726) (d:=555) p119027543 p119028653 (by decide +kernel))
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p119115391 : Nat.Prime 119115391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (47, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p47 (.cons p3673 .nil)))))) (by decide +kernel)
private theorem p119115397 : Nat.Prime 119115397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 2), (107, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p107 .nil)))) (by decide +kernel)
private theorem row2727 : Covered 2727 2728 :=
  one (certified_pair (j:=2727) (d:=3) p119115391 p119115397 (by decide +kernel))
private theorem p18719 : Nat.Prime 18719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (191, 1)]) (.cons p2 (.cons p7 (.cons p191 .nil))) (by decide +kernel)
private theorem p119202593 : Nat.Prime 119202593 :=
  certified_prime (a:=3) (f:=[(2, 5), (199, 1), (18719, 1)]) (.cons p2 (.cons p199 (.cons p18719 .nil))) (by decide +kernel)
private theorem p183389 : Nat.Prime 183389 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (127, 1)]) (.cons p2 (.cons p19 (.cons p127 .nil))) (by decide +kernel)
private theorem p119202851 : Nat.Prime 119202851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (183389, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p183389 .nil)))) (by decide +kernel)
private theorem row2728 : Covered 2728 2729 :=
  one (certified_pair (j:=2728) (d:=129) p119202593 p119202851 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p119289851 : Nat.Prime 119289851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (37, 1), (3793, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p3793 .nil))))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p9473 : Nat.Prime 9473 :=
  certified_prime (a:=3) (f:=[(2, 8), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p18947 : Nat.Prime 18947 :=
  certified_prime (a:=2) (f:=[(2, 1), (9473, 1)]) (.cons p2 (.cons p9473 .nil)) (by decide +kernel)
private theorem p119290313 : Nat.Prime 119290313 :=
  certified_prime (a:=3) (f:=[(2, 3), (787, 1), (18947, 1)]) (.cons p2 (.cons p787 (.cons p18947 .nil))) (by decide +kernel)
private theorem row2729 : Covered 2729 2730 :=
  one (certified_pair (j:=2729) (d:=231) p119289851 p119290313 (by decide +kernel))
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p11279 : Nat.Prime 11279 :=
  certified_prime (a:=7) (f:=[(2, 1), (5639, 1)]) (.cons p2 (.cons p5639 .nil)) (by decide +kernel)
private theorem p473719 : Nat.Prime 473719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11279 .nil)))) (by decide +kernel)
private theorem p119377189 : Nat.Prime 119377189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (473719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p473719 .nil)))) (by decide +kernel)
private theorem p196993 : Nat.Prime 196993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p119377759 : Nat.Prime 119377759 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (101, 1), (196993, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p196993 .nil)))) (by decide +kernel)
private theorem row2730 : Covered 2730 2731 :=
  one (certified_pair (j:=2730) (d:=285) p119377189 p119377759 (by decide +kernel))
private theorem p179917 : Nat.Prime 179917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p47 .nil))))) (by decide +kernel)
private theorem p119464889 : Nat.Prime 119464889 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (179917, 1)]) (.cons p2 (.cons p83 (.cons p179917 .nil))) (by decide +kernel)
private theorem p68737 : Nat.Prime 68737 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p119464907 : Nat.Prime 119464907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (79, 1), (68737, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p68737 .nil)))) (by decide +kernel)
private theorem row2731 : Covered 2731 2732 :=
  one (certified_pair (j:=2731) (d:=9) p119464889 p119464907 (by decide +kernel))
private theorem p5434189 : Nat.Prime 5434189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (151, 1), (2999, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p2999 .nil)))) (by decide +kernel)
private theorem p119552159 : Nat.Prime 119552159 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (5434189, 1)]) (.cons p2 (.cons p11 (.cons p5434189 .nil))) (by decide +kernel)
private theorem p138371 : Nat.Prime 138371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (101, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p137 .nil)))) (by decide +kernel)
private theorem p29888137 : Nat.Prime 29888137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (138371, 1)]) (.cons p2 (.cons p3 (.cons p138371 .nil))) (by decide +kernel)
private theorem p119552549 : Nat.Prime 119552549 :=
  certified_prime (a:=2) (f:=[(2, 2), (29888137, 1)]) (.cons p2 (.cons p29888137 .nil)) (by decide +kernel)
private theorem row2732 : Covered 2732 2733 :=
  one (certified_pair (j:=2732) (d:=195) p119552159 p119552549 (by decide +kernel))
private theorem p119639797 : Nat.Prime 119639797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (467, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p467 (.cons p577 .nil))))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p24317 : Nat.Prime 24317 :=
  certified_prime (a:=2) (f:=[(2, 2), (6079, 1)]) (.cons p2 (.cons p6079 .nil)) (by decide +kernel)
private theorem p486341 : Nat.Prime 486341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (24317, 1)]) (.cons p2 (.cons p5 (.cons p24317 .nil))) (by decide +kernel)
private theorem p119639887 : Nat.Prime 119639887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (486341, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p486341 .nil)))) (by decide +kernel)
private theorem row2733 : Covered 2733 2734 :=
  one (certified_pair (j:=2733) (d:=45) p119639797 p119639887 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p31607 : Nat.Prime 31607 :=
  certified_prime (a:=5) (f:=[(2, 1), (15803, 1)]) (.cons p2 (.cons p15803 .nil)) (by decide +kernel)
private theorem p119727317 : Nat.Prime 119727317 :=
  certified_prime (a:=2) (f:=[(2, 2), (947, 1), (31607, 1)]) (.cons p2 (.cons p947 (.cons p31607 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p581201 : Nat.Prime 581201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (1453, 1)]) (.cons p2 (.cons p5 (.cons p1453 .nil))) (by decide +kernel)
private theorem p119727407 : Nat.Prime 119727407 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (581201, 1)]) (.cons p2 (.cons p103 (.cons p581201 .nil))) (by decide +kernel)
private theorem row2734 : Covered 2734 2735 :=
  one (certified_pair (j:=2734) (d:=45) p119727317 p119727407 (by decide +kernel))
private theorem p576031 : Nat.Prime 576031 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p119814449 : Nat.Prime 119814449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (576031, 1)]) (.cons p2 (.cons p13 (.cons p576031 .nil))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p59907689 : Nat.Prime 59907689 :=
  certified_prime (a:=3) (f:=[(2, 3), (1193, 1), (6277, 1)]) (.cons p2 (.cons p1193 (.cons p6277 .nil))) (by decide +kernel)
private theorem p119815379 : Nat.Prime 119815379 :=
  certified_prime (a:=2) (f:=[(2, 1), (59907689, 1)]) (.cons p2 (.cons p59907689 .nil)) (by decide +kernel)
private theorem row2735 : Covered 2735 2736 :=
  one (certified_pair (j:=2735) (d:=465) p119814449 p119815379 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p119902357 : Nat.Prime 119902357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (29, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p1823 .nil))))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p119902639 : Nat.Prime 119902639 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (1277, 1), (15649, 1)]) (.cons p2 (.cons p3 (.cons p1277 (.cons p15649 .nil)))) (by decide +kernel)
private theorem row2736 : Covered 2736 2737 :=
  one (certified_pair (j:=2736) (d:=141) p119902357 p119902639 (by decide +kernel))
private theorem p23509 : Nat.Prime 23509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p119989937 : Nat.Prime 119989937 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (29, 1), (23509, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p23509 .nil)))) (by decide +kernel)
private theorem p40813 : Nat.Prime 40813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1714147 : Nat.Prime 1714147 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (40813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p40813 .nil)))) (by decide +kernel)
private theorem p119990291 : Nat.Prime 119990291 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (1714147, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1714147 .nil)))) (by decide +kernel)
private theorem row2737 : Covered 2737 2738 :=
  one (certified_pair (j:=2737) (d:=177) p119989937 p119990291 (by decide +kernel))
private theorem p31189 : Nat.Prime 31189 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 .nil)))) (by decide +kernel)
private theorem p120077651 : Nat.Prime 120077651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (31189, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31189 .nil))))) (by decide +kernel)
private theorem p394993 : Nat.Prime 394993 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p120077873 : Nat.Prime 120077873 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (394993, 1)]) (.cons p2 (.cons p19 (.cons p394993 .nil))) (by decide +kernel)
private theorem row2738 : Covered 2738 2739 :=
  one (certified_pair (j:=2738) (d:=111) p120077651 p120077873 (by decide +kernel))
private theorem p238423 : Nat.Prime 238423 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (79, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p503 .nil)))) (by decide +kernel)
private theorem p120165193 : Nat.Prime 120165193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (238423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p238423 .nil)))) (by decide +kernel)
private theorem p12401 : Nat.Prime 12401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p120165691 : Nat.Prime 120165691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (12401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p12401 .nil)))))) (by decide +kernel)
private theorem row2739 : Covered 2739 2740 :=
  one (certified_pair (j:=2739) (d:=249) p120165193 p120165691 (by decide +kernel))
private theorem p62501 : Nat.Prime 62501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 6)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p125003 : Nat.Prime 125003 :=
  certified_prime (a:=2) (f:=[(2, 1), (62501, 1)]) (.cons p2 (.cons p62501 .nil)) (by decide +kernel)
private theorem p120252887 : Nat.Prime 120252887 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (125003, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p125003 .nil)))) (by decide +kernel)
private theorem p5651 : Nat.Prime 5651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p858953 : Nat.Prime 858953 :=
  certified_prime (a:=5) (f:=[(2, 3), (19, 1), (5651, 1)]) (.cons p2 (.cons p19 (.cons p5651 .nil))) (by decide +kernel)
private theorem p120253421 : Nat.Prime 120253421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (858953, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p858953 .nil)))) (by decide +kernel)
private theorem row2740 : Covered 2740 2741 :=
  one (certified_pair (j:=2740) (d:=267) p120252887 p120253421 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p71039 : Nat.Prime 71039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (3229, 1)]) (.cons p2 (.cons p11 (.cons p3229 .nil))) (by decide +kernel)
private theorem p120340067 : Nat.Prime 120340067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (71039, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p71039 .nil)))) (by decide +kernel)
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p20663 : Nat.Prime 20663 :=
  certified_prime (a:=5) (f:=[(2, 1), (10331, 1)]) (.cons p2 (.cons p10331 .nil)) (by decide +kernel)
private theorem p289283 : Nat.Prime 289283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (20663, 1)]) (.cons p2 (.cons p7 (.cons p20663 .nil))) (by decide +kernel)
private theorem p120341729 : Nat.Prime 120341729 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (289283, 1)]) (.cons p2 (.cons p13 (.cons p289283 .nil))) (by decide +kernel)
private theorem row2741 : Covered 2741 2742 :=
  one (certified_pair (j:=2741) (d:=831) p120340067 p120341729 (by decide +kernel))
private theorem p120428491 : Nat.Prime 120428491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (31, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p31 (.cons p1423 .nil))))))) (by decide +kernel)
private theorem p61949 : Nat.Prime 61949 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (911, 1)]) (.cons p2 (.cons p17 (.cons p911 .nil))) (by decide +kernel)
private theorem p120428857 : Nat.Prime 120428857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 5), (61949, 1)]) (.cons p2 (.cons p3 (.cons p61949 .nil))) (by decide +kernel)
private theorem row2742 : Covered 2742 2743 :=
  one (certified_pair (j:=2742) (d:=183) p120428491 p120428857 (by decide +kernel))
private theorem p927049 : Nat.Prime 927049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 .nil)))) (by decide +kernel)
private theorem p120516371 : Nat.Prime 120516371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (927049, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p927049 .nil)))) (by decide +kernel)
private theorem p120516593 : Nat.Prime 120516593 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31, 1), (103, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p103 (.cons p337 .nil))))) (by decide +kernel)
private theorem row2743 : Covered 2743 2744 :=
  one (certified_pair (j:=2743) (d:=111) p120516371 p120516593 (by decide +kernel))
private theorem p120604313 : Nat.Prime 120604313 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (83, 1), (4909, 1)]) (.cons p2 (.cons p37 (.cons p83 (.cons p4909 .nil)))) (by decide +kernel)
private theorem p120604331 : Nat.Prime 120604331 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 2), (29, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p491 .nil)))))) (by decide +kernel)
private theorem row2744 : Covered 2744 2745 :=
  one (certified_pair (j:=2744) (d:=9) p120604313 p120604331 (by decide +kernel))
private theorem p120692137 : Nat.Prime 120692137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1), (191, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p191 (.cons p233 .nil))))) (by decide +kernel)
private theorem p120692251 : Nat.Prime 120692251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3), (7, 1), (79, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p97 .nil)))))) (by decide +kernel)
private theorem row2745 : Covered 2745 2746 :=
  one (certified_pair (j:=2745) (d:=57) p120692137 p120692251 (by decide +kernel))
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p18043 : Nat.Prime 18043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p120779843 : Nat.Prime 120779843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3347, 1), (18043, 1)]) (.cons p2 (.cons p3347 (.cons p18043 .nil))) (by decide +kernel)
private theorem p24509 : Nat.Prime 24509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (557, 1)]) (.cons p2 (.cons p11 (.cons p557 .nil))) (by decide +kernel)
private theorem p120780353 : Nat.Prime 120780353 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (24509, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p24509 .nil)))) (by decide +kernel)
private theorem row2746 : Covered 2746 2747 :=
  one (certified_pair (j:=2746) (d:=255) p120779843 p120780353 (by decide +kernel))
private theorem p208393 : Nat.Prime 208393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p457 .nil)))) (by decide +kernel)
private theorem p120867941 : Nat.Prime 120867941 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (29, 1), (208393, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p208393 .nil)))) (by decide +kernel)
private theorem p22349 : Nat.Prime 22349 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (151, 1)]) (.cons p2 (.cons p37 (.cons p151 .nil))) (by decide +kernel)
private theorem p44699 : Nat.Prime 44699 :=
  certified_prime (a:=2) (f:=[(2, 1), (22349, 1)]) (.cons p2 (.cons p22349 .nil)) (by decide +kernel)
private theorem p89399 : Nat.Prime 89399 :=
  certified_prime (a:=7) (f:=[(2, 1), (44699, 1)]) (.cons p2 (.cons p44699 .nil)) (by decide +kernel)
private theorem p178799 : Nat.Prime 178799 :=
  certified_prime (a:=11) (f:=[(2, 1), (89399, 1)]) (.cons p2 (.cons p89399 .nil)) (by decide +kernel)
private theorem p60434063 : Nat.Prime 60434063 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (178799, 1)]) (.cons p2 (.cons p13 (.cons p178799 .nil))) (by decide +kernel)
private theorem p120868127 : Nat.Prime 120868127 :=
  certified_prime (a:=5) (f:=[(2, 1), (60434063, 1)]) (.cons p2 (.cons p60434063 .nil)) (by decide +kernel)
private theorem row2747 : Covered 2747 2748 :=
  one (certified_pair (j:=2747) (d:=93) p120867941 p120868127 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p120955771 : Nat.Prime 120955771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (67, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p67 (.cons p1543 .nil)))))) (by decide +kernel)
private theorem p120956233 : Nat.Prime 120956233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (83, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p83 (.cons p1481 .nil))))) (by decide +kernel)
private theorem row2748 : Covered 2748 2749 :=
  one (certified_pair (j:=2748) (d:=231) p120955771 p120956233 (by decide +kernel))
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p1513049 : Nat.Prime 1513049 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (6101, 1)]) (.cons p2 (.cons p31 (.cons p6101 .nil))) (by decide +kernel)
private theorem p121043921 : Nat.Prime 121043921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1513049, 1)]) (.cons p2 (.cons p5 (.cons p1513049 .nil))) (by decide +kernel)
private theorem p121044083 : Nat.Prime 121044083 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (269, 1), (4787, 1)]) (.cons p2 (.cons p47 (.cons p269 (.cons p4787 .nil)))) (by decide +kernel)
private theorem row2749 : Covered 2749 2750 :=
  one (certified_pair (j:=2749) (d:=81) p121043921 p121044083 (by decide +kernel))
private theorem p688249 : Nat.Prime 688249 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (11, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p60565913 : Nat.Prime 60565913 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (688249, 1)]) (.cons p2 (.cons p11 (.cons p688249 .nil))) (by decide +kernel)
private theorem p121131827 : Nat.Prime 121131827 :=
  certified_prime (a:=2) (f:=[(2, 1), (60565913, 1)]) (.cons p2 (.cons p60565913 .nil)) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1514153 : Nat.Prime 1514153 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (4027, 1)]) (.cons p2 (.cons p47 (.cons p4027 .nil))) (by decide +kernel)
private theorem p121132241 : Nat.Prime 121132241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1514153, 1)]) (.cons p2 (.cons p5 (.cons p1514153 .nil))) (by decide +kernel)
private theorem row2750 : Covered 2750 2751 :=
  one (certified_pair (j:=2750) (d:=207) p121131827 p121132241 (by decide +kernel))
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p37483 : Nat.Prime 37483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6247, 1)]) (.cons p2 (.cons p3 (.cons p6247 .nil))) (by decide +kernel)
private theorem p121220023 : Nat.Prime 121220023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (37483, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p37483 .nil))))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p13523 : Nat.Prime 13523 :=
  certified_prime (a:=2) (f:=[(2, 1), (6761, 1)]) (.cons p2 (.cons p6761 .nil)) (by decide +kernel)
private theorem p121220173 : Nat.Prime 121220173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (83, 1), (13523, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p13523 .nil)))) (by decide +kernel)
private theorem row2751 : Covered 2751 2752 :=
  one (certified_pair (j:=2751) (d:=75) p121220023 p121220173 (by decide +kernel))
private theorem p13049 : Nat.Prime 13049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p233 .nil))) (by decide +kernel)
private theorem p26099 : Nat.Prime 26099 :=
  certified_prime (a:=2) (f:=[(2, 1), (13049, 1)]) (.cons p2 (.cons p13049 .nil)) (by decide +kernel)
private theorem p8664869 : Nat.Prime 8664869 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (26099, 1)]) (.cons p2 (.cons p83 (.cons p26099 .nil))) (by decide +kernel)
private theorem p121308167 : Nat.Prime 121308167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (8664869, 1)]) (.cons p2 (.cons p7 (.cons p8664869 .nil))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p121308221 : Nat.Prime 121308221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (193, 1), (2857, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p193 (.cons p2857 .nil))))) (by decide +kernel)
private theorem row2752 : Covered 2752 2753 :=
  one (certified_pair (j:=2752) (d:=27) p121308167 p121308221 (by decide +kernel))
private theorem p933817 : Nat.Prime 933817 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p73 .nil))))) (by decide +kernel)
private theorem p121396211 : Nat.Prime 121396211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (933817, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p933817 .nil)))) (by decide +kernel)
private theorem p632273 : Nat.Prime 632273 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (919, 1)]) (.cons p2 (.cons p43 (.cons p919 .nil))) (by decide +kernel)
private theorem p7587277 : Nat.Prime 7587277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (632273, 1)]) (.cons p2 (.cons p3 (.cons p632273 .nil))) (by decide +kernel)
private theorem p121396433 : Nat.Prime 121396433 :=
  certified_prime (a:=3) (f:=[(2, 4), (7587277, 1)]) (.cons p2 (.cons p7587277 .nil)) (by decide +kernel)
private theorem row2753 : Covered 2753 2754 :=
  one (certified_pair (j:=2753) (d:=111) p121396211 p121396433 (by decide +kernel))
private theorem p578497 : Nat.Prime 578497 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p131 .nil)))) (by decide +kernel)
private theorem p121484371 : Nat.Prime 121484371 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (578497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p578497 .nil))))) (by decide +kernel)
private theorem p843643 : Nat.Prime 843643 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (17, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p919 .nil)))) (by decide +kernel)
private theorem p121484593 : Nat.Prime 121484593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (843643, 1)]) (.cons p2 (.cons p3 (.cons p843643 .nil))) (by decide +kernel)
private theorem row2754 : Covered 2754 2755 :=
  one (certified_pair (j:=2754) (d:=111) p121484371 p121484593 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p5526019 : Nat.Prime 5526019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (523, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p587 .nil)))) (by decide +kernel)
private theorem p121572419 : Nat.Prime 121572419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (5526019, 1)]) (.cons p2 (.cons p11 (.cons p5526019 .nil))) (by decide +kernel)
private theorem p121572929 : Nat.Prime 121572929 :=
  certified_prime (a:=3) (f:=[(2, 6), (653, 1), (2909, 1)]) (.cons p2 (.cons p653 (.cons p2909 .nil))) (by decide +kernel)
private theorem row2755 : Covered 2755 2756 :=
  one (certified_pair (j:=2755) (d:=255) p121572419 p121572929 (by decide +kernel))
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p121660859 : Nat.Prime 121660859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (41, 1), (4651, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p41 (.cons p4651 .nil))))) (by decide +kernel)
private theorem p237619 : Nat.Prime 237619 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (43, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p307 .nil)))) (by decide +kernel)
private theorem p15207617 : Nat.Prime 15207617 :=
  certified_prime (a:=3) (f:=[(2, 6), (237619, 1)]) (.cons p2 (.cons p237619 .nil)) (by decide +kernel)
private theorem p121660937 : Nat.Prime 121660937 :=
  certified_prime (a:=3) (f:=[(2, 3), (15207617, 1)]) (.cons p2 (.cons p15207617 .nil)) (by decide +kernel)
private theorem row2756 : Covered 2756 2757 :=
  one (certified_pair (j:=2756) (d:=39) p121660859 p121660937 (by decide +kernel))
private theorem p48313 : Nat.Prime 48313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p121748761 : Nat.Prime 121748761 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (48313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p48313 .nil))))) (by decide +kernel)
private theorem p121749547 : Nat.Prime 121749547 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (73, 1), (83, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p83 (.cons p197 .nil)))))) (by decide +kernel)
private theorem row2757 : Covered 2757 2758 :=
  one (certified_pair (j:=2757) (d:=393) p121748761 p121749547 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p60918563 : Nat.Prime 60918563 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (601, 1), (859, 1)]) (.cons p2 (.cons p59 (.cons p601 (.cons p859 .nil)))) (by decide +kernel)
private theorem p121837127 : Nat.Prime 121837127 :=
  certified_prime (a:=5) (f:=[(2, 1), (60918563, 1)]) (.cons p2 (.cons p60918563 .nil)) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p24683 : Nat.Prime 24683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p49367 : Nat.Prime 49367 :=
  certified_prime (a:=5) (f:=[(2, 1), (24683, 1)]) (.cons p2 (.cons p24683 .nil)) (by decide +kernel)
private theorem p121837757 : Nat.Prime 121837757 :=
  certified_prime (a:=2) (f:=[(2, 2), (617, 1), (49367, 1)]) (.cons p2 (.cons p617 (.cons p49367 .nil))) (by decide +kernel)
private theorem row2758 : Covered 2758 2759 :=
  one (certified_pair (j:=2758) (d:=315) p121837127 p121837757 (by decide +kernel))
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p60962873 : Nat.Prime 60962873 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (71, 1), (3701, 1)]) (.cons p2 (.cons p29 (.cons p71 (.cons p3701 .nil)))) (by decide +kernel)
private theorem p121925747 : Nat.Prime 121925747 :=
  certified_prime (a:=2) (f:=[(2, 1), (60962873, 1)]) (.cons p2 (.cons p60962873 .nil)) (by decide +kernel)
private theorem p1088623 : Nat.Prime 1088623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (197, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p307 .nil)))) (by decide +kernel)
private theorem p121925777 : Nat.Prime 121925777 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1088623, 1)]) (.cons p2 (.cons p7 (.cons p1088623 .nil))) (by decide +kernel)
private theorem row2759 : Covered 2759 2760 :=
  one (certified_pair (j:=2759) (d:=15) p121925747 p121925777 (by decide +kernel))
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p122014027 : Nat.Prime 122014027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (107, 1), (7039, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p7039 .nil)))) (by decide +kernel)
private theorem p122014201 : Nat.Prime 122014201 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (11, 1), (19, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p139 .nil))))))) (by decide +kernel)
private theorem row2760 : Covered 2760 2761 :=
  one (certified_pair (j:=2760) (d:=87) p122014027 p122014201 (by decide +kernel))
private theorem p7631383 : Nat.Prime 7631383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p2689 .nil))))) (by decide +kernel)
private theorem p122102129 : Nat.Prime 122102129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7631383, 1)]) (.cons p2 (.cons p7631383 .nil)) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p122102867 : Nat.Prime 122102867 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (269, 1), (3109, 1)]) (.cons p2 (.cons p73 (.cons p269 (.cons p3109 .nil)))) (by decide +kernel)
private theorem row2761 : Covered 2761 2762 :=
  one (certified_pair (j:=2761) (d:=369) p122102129 p122102867 (by decide +kernel))
private theorem p132241 : Nat.Prime 132241 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p793447 : Nat.Prime 793447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (132241, 1)]) (.cons p2 (.cons p3 (.cons p132241 .nil))) (by decide +kernel)
private theorem p122190839 : Nat.Prime 122190839 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 1), (11, 1), (793447, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p793447 .nil)))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p745067 : Nat.Prime 745067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (2801, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2801 .nil)))) (by decide +kernel)
private theorem p122190989 : Nat.Prime 122190989 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (745067, 1)]) (.cons p2 (.cons p41 (.cons p745067 .nil))) (by decide +kernel)
private theorem row2762 : Covered 2762 2763 :=
  one (certified_pair (j:=2762) (d:=75) p122190839 p122190989 (by decide +kernel))
private theorem p110161 : Nat.Prime 110161 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p122278711 : Nat.Prime 122278711 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (110161, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p110161 .nil))))) (by decide +kernel)
private theorem p30059 : Nat.Prime 30059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p113 .nil)))) (by decide +kernel)
private theorem p122280013 : Nat.Prime 122280013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (113, 1), (30059, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p30059 .nil)))) (by decide +kernel)
private theorem row2763 : Covered 2763 2764 :=
  one (certified_pair (j:=2763) (d:=651) p122278711 p122280013 (by decide +kernel))
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p18059 : Nat.Prime 18059 :=
  certified_prime (a:=2) (f:=[(2, 1), (9029, 1)]) (.cons p2 (.cons p9029 .nil)) (by decide +kernel)
private theorem p4370279 : Nat.Prime 4370279 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 2), (18059, 1)]) (.cons p2 (.cons p11 (.cons p18059 .nil))) (by decide +kernel)
private theorem p8740559 : Nat.Prime 8740559 :=
  certified_prime (a:=7) (f:=[(2, 1), (4370279, 1)]) (.cons p2 (.cons p4370279 .nil)) (by decide +kernel)
private theorem p122367827 : Nat.Prime 122367827 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (8740559, 1)]) (.cons p2 (.cons p7 (.cons p8740559 .nil))) (by decide +kernel)
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p122367857 : Nat.Prime 122367857 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (73, 1), (8059, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p8059 .nil)))) (by decide +kernel)
private theorem row2764 : Covered 2764 2765 :=
  one (certified_pair (j:=2764) (d:=15) p122367827 p122367857 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p122456189 : Nat.Prime 122456189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4831, 1), (6337, 1)]) (.cons p2 (.cons p4831 (.cons p6337 .nil))) (by decide +kernel)
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p122456519 : Nat.Prime 122456519 :=
  certified_prime (a:=11) (f:=[(2, 1), (43, 1), (113, 1), (12601, 1)]) (.cons p2 (.cons p43 (.cons p113 (.cons p12601 .nil)))) (by decide +kernel)
private theorem row2765 : Covered 2765 2766 :=
  one (certified_pair (j:=2765) (d:=165) p122456189 p122456519 (by decide +kernel))
private theorem p12071 : Nat.Prime 12071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2269349 : Nat.Prime 2269349 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (12071, 1)]) (.cons p2 (.cons p47 (.cons p12071 .nil))) (by decide +kernel)
private theorem p122544847 : Nat.Prime 122544847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (2269349, 1)]) (.cons p2 (.cons p3 (.cons p2269349 .nil))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p122544949 : Nat.Prime 122544949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2239, 1), (4561, 1)]) (.cons p2 (.cons p3 (.cons p2239 (.cons p4561 .nil)))) (by decide +kernel)
private theorem row2766 : Covered 2766 2767 :=
  one (certified_pair (j:=2766) (d:=51) p122544847 p122544949 (by decide +kernel))
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p533189 : Nat.Prime 533189 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (7841, 1)]) (.cons p2 (.cons p17 (.cons p7841 .nil))) (by decide +kernel)
private theorem p122633471 : Nat.Prime 122633471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (533189, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p533189 .nil)))) (by decide +kernel)
private theorem p122633477 : Nat.Prime 122633477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 4), (113, 2)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem row2767 : Covered 2767 2768 :=
  one (certified_pair (j:=2767) (d:=3) p122633471 p122633477 (by decide +kernel))
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p8765849 : Nat.Prime 8765849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (12041, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p12041 .nil)))) (by decide +kernel)
private theorem p122721887 : Nat.Prime 122721887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (8765849, 1)]) (.cons p2 (.cons p7 (.cons p8765849 .nil))) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p122722277 : Nat.Prime 122722277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3673, 1), (8353, 1)]) (.cons p2 (.cons p3673 (.cons p8353 .nil))) (by decide +kernel)
private theorem row2768 : Covered 2768 2769 :=
  one (certified_pair (j:=2768) (d:=195) p122721887 p122722277 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p122810461 : Nat.Prime 122810461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (997, 1), (2053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p997 (.cons p2053 .nil))))) (by decide +kernel)
private theorem p14843 : Nat.Prime 14843 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (181, 1)]) (.cons p2 (.cons p41 (.cons p181 .nil))) (by decide +kernel)
private theorem p122810983 : Nat.Prime 122810983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (197, 1), (14843, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p14843 .nil))))) (by decide +kernel)
private theorem row2769 : Covered 2769 2770 :=
  one (certified_pair (j:=2769) (d:=261) p122810461 p122810983 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p122899331 : Nat.Prime 122899331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1571, 1), (7823, 1)]) (.cons p2 (.cons p5 (.cons p1571 (.cons p7823 .nil)))) (by decide +kernel)
private theorem p122899457 : Nat.Prime 122899457 :=
  certified_prime (a:=3) (f:=[(2, 10), (257, 1), (467, 1)]) (.cons p2 (.cons p257 (.cons p467 .nil))) (by decide +kernel)
private theorem row2770 : Covered 2770 2771 :=
  one (certified_pair (j:=2770) (d:=63) p122899331 p122899457 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p122987873 : Nat.Prime 122987873 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (619, 1), (887, 1)]) (.cons p2 (.cons p7 (.cons p619 (.cons p887 .nil)))) (by decide +kernel)
private theorem p1008101 : Nat.Prime 1008101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (593, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p593 .nil)))) (by decide +kernel)
private theorem p122988323 : Nat.Prime 122988323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (1008101, 1)]) (.cons p2 (.cons p61 (.cons p1008101 .nil))) (by decide +kernel)
private theorem row2771 : Covered 2771 2772 :=
  one (certified_pair (j:=2771) (d:=225) p122987873 p122988323 (by decide +kernel))
private theorem p25169 : Nat.Prime 25169 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (13, 1)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p123076411 : Nat.Prime 123076411 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (163, 1), (25169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p25169 .nil))))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p5128219 : Nat.Prime 5128219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (4129, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4129 .nil)))) (by decide +kernel)
private theorem p123077257 : Nat.Prime 123077257 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5128219, 1)]) (.cons p2 (.cons p3 (.cons p5128219 .nil))) (by decide +kernel)
private theorem row2772 : Covered 2772 2773 :=
  one (certified_pair (j:=2772) (d:=423) p123076411 p123077257 (by decide +kernel))
private theorem p4398769 : Nat.Prime 4398769 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (11, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p123165533 : Nat.Prime 123165533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4398769, 1)]) (.cons p2 (.cons p7 (.cons p4398769 .nil))) (by decide +kernel)
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p123165671 : Nat.Prime 123165671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1301, 1), (9467, 1)]) (.cons p2 (.cons p5 (.cons p1301 (.cons p9467 .nil)))) (by decide +kernel)
private theorem row2773 : Covered 2773 2774 :=
  one (certified_pair (j:=2773) (d:=69) p123165533 p123165671 (by decide +kernel))
private theorem p82721 : Nat.Prime 82721 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p123254291 : Nat.Prime 123254291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (149, 1), (82721, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p82721 .nil)))) (by decide +kernel)
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p123254513 : Nat.Prime 123254513 :=
  certified_prime (a:=6) (f:=[(2, 4), (31, 1), (43, 1), (5779, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p5779 .nil)))) (by decide +kernel)
private theorem row2774 : Covered 2774 2775 :=
  one (certified_pair (j:=2774) (d:=111) p123254291 p123254513 (by decide +kernel))
private theorem p123343021 : Nat.Prime 123343021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (23, 1), (9931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p9931 .nil))))) (by decide +kernel)
private theorem p20557241 : Nat.Prime 20557241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (19, 1), (2459, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p2459 .nil))))) (by decide +kernel)
private theorem p123343447 : Nat.Prime 123343447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (20557241, 1)]) (.cons p2 (.cons p3 (.cons p20557241 .nil))) (by decide +kernel)
private theorem row2775 : Covered 2775 2776 :=
  one (certified_pair (j:=2775) (d:=213) p123343021 p123343447 (by decide +kernel))
private theorem p221999 : Nat.Prime 221999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (101, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p157 .nil)))) (by decide +kernel)
private theorem p443999 : Nat.Prime 443999 :=
  certified_prime (a:=17) (f:=[(2, 1), (221999, 1)]) (.cons p2 (.cons p221999 .nil)) (by decide +kernel)
private theorem p123431723 : Nat.Prime 123431723 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (443999, 1)]) (.cons p2 (.cons p139 (.cons p443999 .nil))) (by decide +kernel)
private theorem p141551 : Nat.Prime 141551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p123432473 : Nat.Prime 123432473 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (141551, 1)]) (.cons p2 (.cons p109 (.cons p141551 .nil))) (by decide +kernel)
private theorem row2776 : Covered 2776 2777 :=
  one (certified_pair (j:=2776) (d:=375) p123431723 p123432473 (by decide +kernel))
private theorem p123520949 : Nat.Prime 123520949 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (37, 1), (131, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p131 (.cons p277 .nil))))) (by decide +kernel)
private theorem p276953 : Nat.Prime 276953 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (2663, 1)]) (.cons p2 (.cons p13 (.cons p2663 .nil))) (by decide +kernel)
private theorem p123521039 : Nat.Prime 123521039 :=
  certified_prime (a:=11) (f:=[(2, 1), (223, 1), (276953, 1)]) (.cons p2 (.cons p223 (.cons p276953 .nil))) (by decide +kernel)
private theorem row2777 : Covered 2777 2778 :=
  one (certified_pair (j:=2777) (d:=45) p123520949 p123521039 (by decide +kernel))
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p123609823 : Nat.Prime 123609823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (37, 1), (4679, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 (.cons p4679 .nil)))))) (by decide +kernel)
private theorem p66457 : Nat.Prime 66457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p123610021 : Nat.Prime 123610021 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (66457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p66457 .nil))))) (by decide +kernel)
private theorem row2778 : Covered 2778 2779 :=
  one (certified_pair (j:=2778) (d:=99) p123609823 p123610021 (by decide +kernel))
private theorem p106453 : Nat.Prime 106453 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (2957, 1)]) (.cons p2 (.cons p3 (.cons p2957 .nil))) (by decide +kernel)
private theorem p123698387 : Nat.Prime 123698387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (83, 1), (106453, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p106453 .nil)))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p105907 : Nat.Prime 105907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p929 .nil)))) (by decide +kernel)
private theorem p123699377 : Nat.Prime 123699377 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (105907, 1)]) (.cons p2 (.cons p73 (.cons p105907 .nil))) (by decide +kernel)
private theorem row2779 : Covered 2779 2780 :=
  one (certified_pair (j:=2779) (d:=495) p123698387 p123699377 (by decide +kernel))
private theorem p15559 : Nat.Prime 15559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p2593 .nil))) (by decide +kernel)
private theorem p3640807 : Nat.Prime 3640807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (15559, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p15559 .nil)))) (by decide +kernel)
private theorem p123787439 : Nat.Prime 123787439 :=
  certified_prime (a:=19) (f:=[(2, 1), (17, 1), (3640807, 1)]) (.cons p2 (.cons p17 (.cons p3640807 .nil))) (by decide +kernel)
private theorem p52631 : Nat.Prime 52631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p277 .nil)))) (by decide +kernel)
private theorem p631573 : Nat.Prime 631573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (52631, 1)]) (.cons p2 (.cons p3 (.cons p52631 .nil))) (by decide +kernel)
private theorem p123788309 : Nat.Prime 123788309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (631573, 1)]) (.cons p2 (.cons p7 (.cons p631573 .nil))) (by decide +kernel)
private theorem row2780 : Covered 2780 2781 :=
  one (certified_pair (j:=2780) (d:=435) p123787439 p123788309 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p123876673 : Nat.Prime 123876673 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (769, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p769 (.cons p839 .nil)))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p20646187 : Nat.Prime 20646187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (10091, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p10091 .nil))))) (by decide +kernel)
private theorem p123877123 : Nat.Prime 123877123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20646187, 1)]) (.cons p2 (.cons p3 (.cons p20646187 .nil))) (by decide +kernel)
private theorem row2781 : Covered 2781 2782 :=
  one (certified_pair (j:=2781) (d:=225) p123876673 p123877123 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p31721 : Nat.Prime 31721 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p123965669 : Nat.Prime 123965669 :=
  certified_prime (a:=2) (f:=[(2, 2), (977, 1), (31721, 1)]) (.cons p2 (.cons p977 (.cons p31721 .nil))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p123966239 : Nat.Prime 123966239 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (1109, 1), (5081, 1)]) (.cons p2 (.cons p11 (.cons p1109 (.cons p5081 .nil)))) (by decide +kernel)
private theorem row2782 : Covered 2782 2783 :=
  one (certified_pair (j:=2782) (d:=285) p123965669 p123966239 (by decide +kernel))
private theorem p66553 : Nat.Prime 66553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 .nil)))) (by decide +kernel)
private theorem p124054793 : Nat.Prime 124054793 :=
  certified_prime (a:=3) (f:=[(2, 3), (233, 1), (66553, 1)]) (.cons p2 (.cons p233 (.cons p66553 .nil))) (by decide +kernel)
private theorem p729737 : Nat.Prime 729737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p157 .nil)))) (by decide +kernel)
private theorem p124055291 : Nat.Prime 124055291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (729737, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p729737 .nil)))) (by decide +kernel)
private theorem row2783 : Covered 2783 2784 :=
  one (certified_pair (j:=2783) (d:=249) p124054793 p124055291 (by decide +kernel))
private theorem p155569 : Nat.Prime 155569 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p124144063 : Nat.Prime 124144063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (155569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p155569 .nil))))) (by decide +kernel)
private theorem p35069 : Nat.Prime 35069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (797, 1)]) (.cons p2 (.cons p11 (.cons p797 .nil))) (by decide +kernel)
private theorem p124144261 : Nat.Prime 124144261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (59, 1), (35069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p35069 .nil))))) (by decide +kernel)
private theorem row2784 : Covered 2784 2785 :=
  one (certified_pair (j:=2784) (d:=99) p124144063 p124144261 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p124233227 : Nat.Prime 124233227 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1489, 1), (3209, 1)]) (.cons p2 (.cons p13 (.cons p1489 (.cons p3209 .nil)))) (by decide +kernel)
private theorem p32693 : Nat.Prime 32693 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (743, 1)]) (.cons p2 (.cons p11 (.cons p743 .nil))) (by decide +kernel)
private theorem p124233401 : Nat.Prime 124233401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (19, 1), (32693, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p32693 .nil)))) (by decide +kernel)
private theorem row2785 : Covered 2785 2786 :=
  one (certified_pair (j:=2785) (d:=87) p124233227 p124233401 (by decide +kernel))
private theorem p7573 : Nat.Prime 7573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p30293 : Nat.Prime 30293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7573, 1)]) (.cons p2 (.cons p7573 .nil)) (by decide +kernel)
private theorem p31080619 : Nat.Prime 31080619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (30293, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p30293 .nil)))) (by decide +kernel)
private theorem p124322477 : Nat.Prime 124322477 :=
  certified_prime (a:=2) (f:=[(2, 2), (31080619, 1)]) (.cons p2 (.cons p31080619 .nil)) (by decide +kernel)
private theorem p8317 : Nat.Prime 8317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p62161259 : Nat.Prime 62161259 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (101, 1), (8317, 1)]) (.cons p2 (.cons p37 (.cons p101 (.cons p8317 .nil)))) (by decide +kernel)
private theorem p124322519 : Nat.Prime 124322519 :=
  certified_prime (a:=17) (f:=[(2, 1), (62161259, 1)]) (.cons p2 (.cons p62161259 .nil)) (by decide +kernel)
private theorem row2786 : Covered 2786 2787 :=
  one (certified_pair (j:=2786) (d:=21) p124322477 p124322519 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p11437 : Nat.Prime 11437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p124411687 : Nat.Prime 124411687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (37, 1), (11437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p11437 .nil))))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p124411741 : Nat.Prime 124411741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (127, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p127 (.cons p563 .nil)))))) (by decide +kernel)
private theorem row2787 : Covered 2787 2788 :=
  one (certified_pair (j:=2787) (d:=27) p124411687 p124411741 (by decide +kernel))
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p56591 : Nat.Prime 56591 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (5659, 1)]) (.cons p2 (.cons p5 (.cons p5659 .nil))) (by decide +kernel)
private theorem p62250101 : Nat.Prime 62250101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (56591, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p56591 .nil)))) (by decide +kernel)
private theorem p124500203 : Nat.Prime 124500203 :=
  certified_prime (a:=2) (f:=[(2, 1), (62250101, 1)]) (.cons p2 (.cons p62250101 .nil)) (by decide +kernel)
private theorem p444649 : Nat.Prime 444649 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (97, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p191 .nil)))) (by decide +kernel)
private theorem p124501721 : Nat.Prime 124501721 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (444649, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p444649 .nil)))) (by decide +kernel)
private theorem row2788 : Covered 2788 2789 :=
  one (certified_pair (j:=2788) (d:=759) p124500203 p124501721 (by decide +kernel))
private theorem p124590101 : Nat.Prime 124590101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1), (151, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p151 (.cons p223 .nil))))) (by decide +kernel)
private theorem p523489 : Nat.Prime 523489 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 1), (7, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p124590383 : Nat.Prime 124590383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (523489, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p523489 .nil)))) (by decide +kernel)
private theorem row2789 : Covered 2789 2790 :=
  one (certified_pair (j:=2789) (d:=141) p124590101 p124590383 (by decide +kernel))
private theorem p33301 : Nat.Prime 33301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p399613 : Nat.Prime 399613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (33301, 1)]) (.cons p2 (.cons p3 (.cons p33301 .nil))) (by decide +kernel)
private theorem p124679257 : Nat.Prime 124679257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (399613, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p399613 .nil)))) (by decide +kernel)
private theorem p15683 : Nat.Prime 15683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7841, 1)]) (.cons p2 (.cons p7841 .nil)) (by decide +kernel)
private theorem p124679851 : Nat.Prime 124679851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (53, 1), (15683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p15683 .nil))))) (by decide +kernel)
private theorem row2790 : Covered 2790 2791 :=
  one (certified_pair (j:=2790) (d:=297) p124679257 p124679851 (by decide +kernel))
private theorem p124768367 : Nat.Prime 124768367 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (37, 1), (137, 1), (397, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p137 (.cons p397 .nil))))) (by decide +kernel)
private theorem p234529 : Nat.Prime 234529 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (7, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p349 .nil)))) (by decide +kernel)
private theorem p124769429 : Nat.Prime 124769429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (234529, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p234529 .nil)))) (by decide +kernel)
private theorem row2791 : Covered 2791 2792 :=
  one (certified_pair (j:=2791) (d:=531) p124768367 p124769429 (by decide +kernel))
private theorem p97241 : Nat.Prime 97241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p583447 : Nat.Prime 583447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (97241, 1)]) (.cons p2 (.cons p3 (.cons p97241 .nil))) (by decide +kernel)
private theorem p124857659 : Nat.Prime 124857659 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (583447, 1)]) (.cons p2 (.cons p107 (.cons p583447 .nil))) (by decide +kernel)
private theorem p202693 : Nat.Prime 202693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p127 .nil))))) (by decide +kernel)
private theorem p124858889 : Nat.Prime 124858889 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (202693, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p202693 .nil)))) (by decide +kernel)
private theorem row2792 : Covered 2792 2793 :=
  one (certified_pair (j:=2792) (d:=615) p124857659 p124858889 (by decide +kernel))
private theorem p29207 : Nat.Prime 29207 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (859, 1)]) (.cons p2 (.cons p17 (.cons p859 .nil))) (by decide +kernel)
private theorem p124947547 : Nat.Prime 124947547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (29207, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p29207 .nil))))) (by decide +kernel)
private theorem p20101 : Nat.Prime 20101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p124947817 : Nat.Prime 124947817 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (37, 1), (20101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p20101 .nil))))) (by decide +kernel)
private theorem row2793 : Covered 2793 2794 :=
  one (certified_pair (j:=2793) (d:=135) p124947547 p124947817 (by decide +kernel))
private theorem p2841749 : Nat.Prime 2841749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (37, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p211 .nil))))) (by decide +kernel)
private theorem p125036957 : Nat.Prime 125036957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2841749, 1)]) (.cons p2 (.cons p11 (.cons p2841749 .nil))) (by decide +kernel)
private theorem p125037287 : Nat.Prime 125037287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (347, 1), (1489, 1)]) (.cons p2 (.cons p11 (.cons p347 (.cons p1489 .nil)))) (by decide +kernel)
private theorem row2794 : Covered 2794 2795 :=
  one (certified_pair (j:=2794) (d:=165) p125036957 p125037287 (by decide +kernel))
private theorem p12512653 : Nat.Prime 12512653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (79, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p79 (.cons p197 .nil))))) (by decide +kernel)
private theorem p125126531 : Nat.Prime 125126531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12512653, 1)]) (.cons p2 (.cons p5 (.cons p12512653 .nil))) (by decide +kernel)
private theorem p125126657 : Nat.Prime 125126657 :=
  certified_prime (a:=3) (f:=[(2, 11), (107, 1), (571, 1)]) (.cons p2 (.cons p107 (.cons p571 .nil))) (by decide +kernel)
private theorem row2795 : Covered 2795 2796 :=
  one (certified_pair (j:=2795) (d:=63) p125126531 p125126657 (by decide +kernel))
private theorem p125215633 : Nat.Prime 125215633 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4), (79, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p16871 : Nat.Prime 16871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p125216563 : Nat.Prime 125216563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1237, 1), (16871, 1)]) (.cons p2 (.cons p3 (.cons p1237 (.cons p16871 .nil)))) (by decide +kernel)
private theorem row2796 : Covered 2796 2797 :=
  one (certified_pair (j:=2796) (d:=465) p125215633 p125216563 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p125305559 : Nat.Prime 125305559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2687, 1), (3331, 1)]) (.cons p2 (.cons p7 (.cons p2687 (.cons p3331 .nil)))) (by decide +kernel)
private theorem p167521 : Nat.Prime 167521 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 .nil)))) (by decide +kernel)
private theorem p125305709 : Nat.Prime 125305709 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (17, 1), (167521, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p167521 .nil)))) (by decide +kernel)
private theorem row2797 : Covered 2797 2798 :=
  one (certified_pair (j:=2797) (d:=75) p125305559 p125305709 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p5699773 : Nat.Prime 5699773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (19, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p641 .nil))))) (by decide +kernel)
private theorem p125395007 : Nat.Prime 125395007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (5699773, 1)]) (.cons p2 (.cons p11 (.cons p5699773 .nil))) (by decide +kernel)
private theorem p104149 : Nat.Prime 104149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p263 .nil)))) (by decide +kernel)
private theorem p125395397 : Nat.Prime 125395397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (104149, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p104149 .nil)))) (by decide +kernel)
private theorem row2798 : Covered 2798 2799 :=
  one (certified_pair (j:=2798) (d:=195) p125395007 p125395397 (by decide +kernel))
private theorem p125483797 : Nat.Prime 125483797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1), (59, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 (.cons p419 .nil))))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p125485807 : Nat.Prime 125485807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (509, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p509 (.cons p2417 .nil))))) (by decide +kernel)
private theorem row2799 : Covered 2799 2800 :=
  one (certified_pair (j:=2799) (d:=1005) p125483797 p125485807 (by decide +kernel))
private theorem p62787089 : Nat.Prime 62787089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (29, 1), (1487, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p125574179 : Nat.Prime 125574179 :=
  certified_prime (a:=2) (f:=[(2, 1), (62787089, 1)]) (.cons p2 (.cons p62787089 .nil)) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p3924209 : Nat.Prime 3924209 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (4157, 1)]) (.cons p2 (.cons p59 (.cons p4157 .nil))) (by decide +kernel)
private theorem p125574689 : Nat.Prime 125574689 :=
  certified_prime (a:=3) (f:=[(2, 5), (3924209, 1)]) (.cons p2 (.cons p3924209 .nil)) (by decide +kernel)
private theorem row2800 : Covered 2800 2801 :=
  one (certified_pair (j:=2800) (d:=255) p125574179 p125574689 (by decide +kernel))
private theorem p9967 : Nat.Prime 9967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p62831969 : Nat.Prime 62831969 :=
  certified_prime (a:=3) (f:=[(2, 5), (197, 1), (9967, 1)]) (.cons p2 (.cons p197 (.cons p9967 .nil))) (by decide +kernel)
private theorem p125663939 : Nat.Prime 125663939 :=
  certified_prime (a:=2) (f:=[(2, 1), (62831969, 1)]) (.cons p2 (.cons p62831969 .nil)) (by decide +kernel)
private theorem p122719 : Nat.Prime 122719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p181 .nil)))) (by decide +kernel)
private theorem p125664257 : Nat.Prime 125664257 :=
  certified_prime (a:=3) (f:=[(2, 10), (122719, 1)]) (.cons p2 (.cons p122719 .nil)) (by decide +kernel)
private theorem row2801 : Covered 2801 2802 :=
  one (certified_pair (j:=2801) (d:=159) p125663939 p125664257 (by decide +kernel))
private theorem p20958961 : Nat.Prime 20958961 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (17, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p467 .nil)))))) (by decide +kernel)
private theorem p125753767 : Nat.Prime 125753767 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (20958961, 1)]) (.cons p2 (.cons p3 (.cons p20958961 .nil))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p125753821 : Nat.Prime 125753821 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (1013, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1013 (.cons p2069 .nil))))) (by decide +kernel)
private theorem row2802 : Covered 2802 2803 :=
  one (certified_pair (j:=2802) (d:=27) p125753767 p125753821 (by decide +kernel))
private theorem p449441 : Nat.Prime 449441 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (53, 2)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p62921741 : Nat.Prime 62921741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (449441, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p449441 .nil)))) (by decide +kernel)
private theorem p125843483 : Nat.Prime 125843483 :=
  certified_prime (a:=2) (f:=[(2, 1), (62921741, 1)]) (.cons p2 (.cons p62921741 .nil)) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p3146089 : Nat.Prime 3146089 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p701 .nil))))) (by decide +kernel)
private theorem p125843561 : Nat.Prime 125843561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3146089, 1)]) (.cons p2 (.cons p5 (.cons p3146089 .nil))) (by decide +kernel)
private theorem row2803 : Covered 2803 2804 :=
  one (certified_pair (j:=2803) (d:=39) p125843483 p125843561 (by decide +kernel))
private theorem p40493 : Nat.Prime 40493 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (191, 1)]) (.cons p2 (.cons p53 (.cons p191 .nil))) (by decide +kernel)
private theorem p125933231 : Nat.Prime 125933231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (311, 1), (40493, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p40493 .nil)))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p642517 : Nat.Prime 642517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (7649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7649 .nil)))) (by decide +kernel)
private theorem p125933333 : Nat.Prime 125933333 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (642517, 1)]) (.cons p2 (.cons p7 (.cons p642517 .nil))) (by decide +kernel)
private theorem row2804 : Covered 2804 2805 :=
  one (certified_pair (j:=2804) (d:=51) p125933231 p125933333 (by decide +kernel))
private theorem p36151 : Nat.Prime 36151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p126022387 : Nat.Prime 126022387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (36151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p36151 .nil))))) (by decide +kernel)
private theorem p126023761 : Nat.Prime 126023761 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (101, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p1733 .nil))))) (by decide +kernel)
private theorem row2805 : Covered 2805 2806 :=
  one (certified_pair (j:=2805) (d:=687) p126022387 p126023761 (by decide +kernel))
private theorem p243461 : Nat.Prime 243461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p47 .nil))))) (by decide +kernel)
private theorem p126112799 : Nat.Prime 126112799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (243461, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p243461 .nil)))) (by decide +kernel)
private theorem p37489 : Nat.Prime 37489 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p126112997 : Nat.Prime 126112997 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 2), (37489, 1)]) (.cons p2 (.cons p29 (.cons p37489 .nil))) (by decide +kernel)
private theorem row2806 : Covered 2806 2807 :=
  one (certified_pair (j:=2806) (d:=99) p126112799 p126112997 (by decide +kernel))
private theorem p126201791 : Nat.Prime 126201791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (13, 1), (71, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p71 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p9421 : Nat.Prime 9421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p126203717 : Nat.Prime 126203717 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (197, 1), (9421, 1)]) (.cons p2 (.cons p17 (.cons p197 (.cons p9421 .nil)))) (by decide +kernel)
private theorem row2807 : Covered 2807 2808 :=
  one (certified_pair (j:=2807) (d:=963) p126201791 p126203717 (by decide +kernel))
private theorem p126292321 : Nat.Prime 126292321 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p67 .nil))))))) (by decide +kernel)
private theorem p126292963 : Nat.Prime 126292963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 2), (199, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p199 (.cons p293 .nil))))) (by decide +kernel)
private theorem row2808 : Covered 2808 2809 :=
  one (certified_pair (j:=2808) (d:=321) p126292321 p126292963 (by decide +kernel))
private theorem p126382397 : Nat.Prime 126382397 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (149, 1), (30293, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p30293 .nil)))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p3717139 : Nat.Prime 3717139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (4457, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p4457 .nil)))) (by decide +kernel)
private theorem p126382727 : Nat.Prime 126382727 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (3717139, 1)]) (.cons p2 (.cons p17 (.cons p3717139 .nil))) (by decide +kernel)
private theorem row2809 : Covered 2809 2810 :=
  one (certified_pair (j:=2809) (d:=165) p126382397 p126382727 (by decide +kernel))
private theorem p31618099 : Nat.Prime 31618099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (149, 1), (11789, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p11789 .nil)))) (by decide +kernel)
private theorem p126472397 : Nat.Prime 126472397 :=
  certified_prime (a:=2) (f:=[(2, 2), (31618099, 1)]) (.cons p2 (.cons p31618099 .nil)) (by decide +kernel)
private theorem p126472631 : Nat.Prime 126472631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (577, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p577 (.cons p953 .nil))))) (by decide +kernel)
private theorem row2810 : Covered 2810 2811 :=
  one (certified_pair (j:=2810) (d:=117) p126472397 p126472631 (by decide +kernel))
private theorem p46771 : Nat.Prime 46771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p126562327 : Nat.Prime 126562327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (46771, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p46771 .nil))))) (by decide +kernel)
private theorem p10151 : Nat.Prime 10151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p126562669 : Nat.Prime 126562669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1039, 1), (10151, 1)]) (.cons p2 (.cons p3 (.cons p1039 (.cons p10151 .nil)))) (by decide +kernel)
private theorem row2811 : Covered 2811 2812 :=
  one (certified_pair (j:=2811) (d:=171) p126562327 p126562669 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p126652217 : Nat.Prime 126652217 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (181, 1), (1861, 1)]) (.cons p2 (.cons p47 (.cons p181 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p7229 : Nat.Prime 7229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p13 (.cons p139 .nil))) (by decide +kernel)
private theorem p173497 : Nat.Prime 173497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7229, 1)]) (.cons p2 (.cons p3 (.cons p7229 .nil))) (by decide +kernel)
private theorem p126652811 : Nat.Prime 126652811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (173497, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p173497 .nil)))) (by decide +kernel)
private theorem row2812 : Covered 2812 2813 :=
  one (certified_pair (j:=2812) (d:=297) p126652217 p126652811 (by decide +kernel))
private theorem p126742481 : Nat.Prime 126742481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (41, 1), (2273, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p2273 .nil))))) (by decide +kernel)
private theorem p4874717 : Nat.Prime 4874717 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 3), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p126742643 : Nat.Prime 126742643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (4874717, 1)]) (.cons p2 (.cons p13 (.cons p4874717 .nil))) (by decide +kernel)
private theorem row2813 : Covered 2813 2814 :=
  one (certified_pair (j:=2813) (d:=81) p126742481 p126742643 (by decide +kernel))
private theorem p528469 : Nat.Prime 528469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (47, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p937 .nil)))) (by decide +kernel)
private theorem p126832561 : Nat.Prime 126832561 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (528469, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p528469 .nil)))) (by decide +kernel)
private theorem p75227 : Nat.Prime 75227 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1297, 1)]) (.cons p2 (.cons p29 (.cons p1297 .nil))) (by decide +kernel)
private theorem p126832723 : Nat.Prime 126832723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (281, 1), (75227, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p75227 .nil)))) (by decide +kernel)
private theorem row2814 : Covered 2814 2815 :=
  one (certified_pair (j:=2814) (d:=81) p126832561 p126832723 (by decide +kernel))
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p126922421 : Nat.Prime 126922421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (883, 1), (7187, 1)]) (.cons p2 (.cons p5 (.cons p883 (.cons p7187 .nil)))) (by decide +kernel)
private theorem p7537 : Nat.Prime 7537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p31730771 : Nat.Prime 31730771 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (421, 1), (7537, 1)]) (.cons p2 (.cons p5 (.cons p421 (.cons p7537 .nil)))) (by decide +kernel)
private theorem p63461543 : Nat.Prime 63461543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31730771, 1)]) (.cons p2 (.cons p31730771 .nil)) (by decide +kernel)
private theorem p126923087 : Nat.Prime 126923087 :=
  certified_prime (a:=5) (f:=[(2, 1), (63461543, 1)]) (.cons p2 (.cons p63461543 .nil)) (by decide +kernel)
private theorem row2815 : Covered 2815 2816 :=
  one (certified_pair (j:=2815) (d:=333) p126922421 p126923087 (by decide +kernel))
private theorem p47287 : Nat.Prime 47287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 .nil)))) (by decide +kernel)
private theorem p127012883 : Nat.Prime 127012883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (79, 1), (47287, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p47287 .nil)))) (by decide +kernel)
private theorem p610639 : Nat.Prime 610639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (31, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p67 .nil))))) (by decide +kernel)
private theorem p127012913 : Nat.Prime 127012913 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (610639, 1)]) (.cons p2 (.cons p13 (.cons p610639 .nil))) (by decide +kernel)
private theorem row2816 : Covered 2816 2817 :=
  one (certified_pair (j:=2816) (d:=15) p127012883 p127012913 (by decide +kernel))
private theorem p127102939 : Nat.Prime 127102939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (109, 2), (1783, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p127103209 : Nat.Prime 127103209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (1499, 1), (3533, 1)]) (.cons p2 (.cons p3 (.cons p1499 (.cons p3533 .nil)))) (by decide +kernel)
private theorem row2817 : Covered 2817 2818 :=
  one (certified_pair (j:=2817) (d:=135) p127102939 p127103209 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p127193177 : Nat.Prime 127193177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (193, 1), (7489, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p7489 .nil)))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p39233 : Nat.Prime 39233 :=
  certified_prime (a:=3) (f:=[(2, 6), (613, 1)]) (.cons p2 (.cons p613 .nil)) (by decide +kernel)
private theorem p127193387 : Nat.Prime 127193387 :=
  certified_prime (a:=2) (f:=[(2, 1), (1621, 1), (39233, 1)]) (.cons p2 (.cons p1621 (.cons p39233 .nil))) (by decide +kernel)
private theorem row2818 : Covered 2818 2819 :=
  one (certified_pair (j:=2818) (d:=105) p127193177 p127193387 (by decide +kernel))
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p127282217 : Nat.Prime 127282217 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (73, 1), (11471, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p11471 .nil)))) (by decide +kernel)
private theorem p51449 : Nat.Prime 51449 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (109, 1)]) (.cons p2 (.cons p59 (.cons p109 .nil))) (by decide +kernel)
private theorem p127284827 : Nat.Prime 127284827 :=
  certified_prime (a:=2) (f:=[(2, 1), (1237, 1), (51449, 1)]) (.cons p2 (.cons p1237 (.cons p51449 .nil))) (by decide +kernel)
private theorem row2819 : Covered 2819 2820 :=
  one (certified_pair (j:=2819) (d:=1305) p127282217 p127284827 (by decide +kernel))
private theorem p4245793 : Nat.Prime 4245793 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (47, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p941 .nil)))) (by decide +kernel)
private theorem p127373791 : Nat.Prime 127373791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4245793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4245793 .nil)))) (by decide +kernel)
private theorem p127373797 : Nat.Prime 127373797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (11, 2), (19, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem row2820 : Covered 2820 2821 :=
  one (certified_pair (j:=2820) (d:=3) p127373791 p127373797 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p127463669 : Nat.Prime 127463669 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (359, 1), (2399, 1)]) (.cons p2 (.cons p37 (.cons p359 (.cons p2399 .nil)))) (by decide +kernel)
private theorem p127464527 : Nat.Prime 127464527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (137, 1), (66457, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p66457 .nil)))) (by decide +kernel)
private theorem row2821 : Covered 2821 2822 :=
  one (certified_pair (j:=2821) (d:=429) p127463669 p127464527 (by decide +kernel))
private theorem p60167 : Nat.Prime 60167 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (449, 1)]) (.cons p2 (.cons p67 (.cons p449 .nil))) (by decide +kernel)
private theorem p127554041 : Nat.Prime 127554041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (60167, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p60167 .nil)))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p127554827 : Nat.Prime 127554827 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (479, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p479 (.cons p827 .nil))))) (by decide +kernel)
private theorem row2822 : Covered 2822 2823 :=
  one (certified_pair (j:=2822) (d:=393) p127554041 p127554827 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p198823 : Nat.Prime 198823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (2549, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2549 .nil)))) (by decide +kernel)
private theorem p127644367 : Nat.Prime 127644367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (198823, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p198823 .nil)))) (by decide +kernel)
private theorem p3545701 : Nat.Prime 3545701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (53, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p223 .nil))))) (by decide +kernel)
private theorem p127645237 : Nat.Prime 127645237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3545701, 1)]) (.cons p2 (.cons p3 (.cons p3545701 .nil))) (by decide +kernel)
private theorem row2823 : Covered 2823 2824 :=
  one (certified_pair (j:=2823) (d:=435) p127644367 p127645237 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p127734857 : Nat.Prime 127734857 :=
  certified_prime (a:=3) (f:=[(2, 3), (3083, 1), (5179, 1)]) (.cons p2 (.cons p3083 (.cons p5179 .nil))) (by decide +kernel)
private theorem p30169 : Nat.Prime 30169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (419, 1)]) (.cons p2 (.cons p3 (.cons p419 .nil))) (by decide +kernel)
private theorem p127735547 : Nat.Prime 127735547 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (73, 1), (30169, 1)]) (.cons p2 (.cons p29 (.cons p73 (.cons p30169 .nil)))) (by decide +kernel)
private theorem row2824 : Covered 2824 2825 :=
  one (certified_pair (j:=2824) (d:=345) p127734857 p127735547 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p127824497 : Nat.Prime 127824497 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (269, 1), (1747, 1)]) (.cons p2 (.cons p17 (.cons p269 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p127826771 : Nat.Prime 127826771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (251, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p251 (.cons p401 .nil))))) (by decide +kernel)
private theorem row2825 : Covered 2825 2826 :=
  one (certified_pair (j:=2825) (d:=1137) p127824497 p127826771 (by decide +kernel))
private theorem p10659673 : Nat.Prime 10659673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (41, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p157 .nil))))) (by decide +kernel)
private theorem p127916077 : Nat.Prime 127916077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10659673, 1)]) (.cons p2 (.cons p3 (.cons p10659673 .nil))) (by decide +kernel)
private theorem p19577 : Nat.Prime 19577 :=
  certified_prime (a:=3) (f:=[(2, 3), (2447, 1)]) (.cons p2 (.cons p2447 .nil)) (by decide +kernel)
private theorem p127916119 : Nat.Prime 127916119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 2), (19577, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19577 .nil)))) (by decide +kernel)
private theorem row2826 : Covered 2826 2827 :=
  one (certified_pair (j:=2826) (d:=21) p127916077 p127916119 (by decide +kernel))
private theorem p385559 : Nat.Prime 385559 :=
  certified_prime (a:=11) (f:=[(2, 1), (263, 1), (733, 1)]) (.cons p2 (.cons p263 (.cons p733 .nil))) (by decide +kernel)
private theorem p128005589 : Nat.Prime 128005589 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (385559, 1)]) (.cons p2 (.cons p83 (.cons p385559 .nil))) (by decide +kernel)
private theorem p11497 : Nat.Prime 11497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p128007599 : Nat.Prime 128007599 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (293, 1), (11497, 1)]) (.cons p2 (.cons p19 (.cons p293 (.cons p11497 .nil)))) (by decide +kernel)
private theorem row2827 : Covered 2827 2828 :=
  one (certified_pair (j:=2827) (d:=1005) p128005589 p128007599 (by decide +kernel))
private theorem p49727 : Nat.Prime 49727 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 2), (47, 1)]) (.cons p2 (.cons p23 (.cons p47 .nil))) (by decide +kernel)
private theorem p128096753 : Nat.Prime 128096753 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (23, 1), (49727, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p49727 .nil)))) (by decide +kernel)
private theorem p180419 : Nat.Prime 180419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (263, 1)]) (.cons p2 (.cons p7 (.cons p263 .nil))) (by decide +kernel)
private theorem p128097491 : Nat.Prime 128097491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (180419, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p180419 .nil)))) (by decide +kernel)
private theorem row2828 : Covered 2828 2829 :=
  one (certified_pair (j:=2828) (d:=369) p128096753 p128097491 (by decide +kernel))
private theorem p128187613 : Nat.Prime 128187613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (47, 1), (79, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p79 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p128187751 : Nat.Prime 128187751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (67, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p2551 .nil))))) (by decide +kernel)
private theorem row2829 : Covered 2829 2830 :=
  one (certified_pair (j:=2829) (d:=69) p128187613 p128187751 (by decide +kernel))
private theorem p16034713 : Nat.Prime 16034713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (727, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p727 (.cons p919 .nil)))) (by decide +kernel)
private theorem p64138853 : Nat.Prime 64138853 :=
  certified_prime (a:=2) (f:=[(2, 2), (16034713, 1)]) (.cons p2 (.cons p16034713 .nil)) (by decide +kernel)
private theorem p128277707 : Nat.Prime 128277707 :=
  certified_prime (a:=2) (f:=[(2, 1), (64138853, 1)]) (.cons p2 (.cons p64138853 .nil)) (by decide +kernel)
private theorem p3206971 : Nat.Prime 3206971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2741 .nil))))) (by decide +kernel)
private theorem p128278841 : Nat.Prime 128278841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3206971, 1)]) (.cons p2 (.cons p5 (.cons p3206971 .nil))) (by decide +kernel)
private theorem row2830 : Covered 2830 2831 :=
  one (certified_pair (j:=2830) (d:=567) p128277707 p128278841 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p12821 : Nat.Prime 12821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p25643 : Nat.Prime 25643 :=
  certified_prime (a:=2) (f:=[(2, 1), (12821, 1)]) (.cons p2 (.cons p12821 .nil)) (by decide +kernel)
private theorem p128368859 : Nat.Prime 128368859 :=
  certified_prime (a:=2) (f:=[(2, 1), (2503, 1), (25643, 1)]) (.cons p2 (.cons p2503 (.cons p25643 .nil))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p128368937 : Nat.Prime 128368937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1949, 1), (8233, 1)]) (.cons p2 (.cons p1949 (.cons p8233 .nil))) (by decide +kernel)
private theorem row2831 : Covered 2831 2832 :=
  one (certified_pair (j:=2831) (d:=39) p128368859 p128368937 (by decide +kernel))
private theorem p128459521 : Nat.Prime 128459521 :=
  certified_prime (a:=13) (f:=[(2, 8), (3, 5), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p2140993 : Nat.Prime 2140993 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 4), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p21409931 : Nat.Prime 21409931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2140993, 1)]) (.cons p2 (.cons p5 (.cons p2140993 .nil))) (by decide +kernel)
private theorem p128459587 : Nat.Prime 128459587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (21409931, 1)]) (.cons p2 (.cons p3 (.cons p21409931 .nil))) (by decide +kernel)
private theorem row2832 : Covered 2832 2833 :=
  one (certified_pair (j:=2832) (d:=33) p128459521 p128459587 (by decide +kernel))
private theorem p21157 : Nat.Prime 21157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p128549933 : Nat.Prime 128549933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (31, 1), (21157, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p21157 .nil)))) (by decide +kernel)
private theorem p19777 : Nat.Prime 19777 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2571011 : Nat.Prime 2571011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (19777, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19777 .nil)))) (by decide +kernel)
private theorem p128550551 : Nat.Prime 128550551 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (2571011, 1)]) (.cons p2 (.cons p5 (.cons p2571011 .nil))) (by decide +kernel)
private theorem row2833 : Covered 2833 2834 :=
  one (certified_pair (j:=2833) (d:=309) p128549933 p128550551 (by decide +kernel))
private theorem p440551 : Nat.Prime 440551 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p89 .nil))))) (by decide +kernel)
private theorem p128640893 : Nat.Prime 128640893 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (440551, 1)]) (.cons p2 (.cons p73 (.cons p440551 .nil))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1837729 : Nat.Prime 1837729 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p128641031 : Nat.Prime 128641031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1837729, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1837729 .nil)))) (by decide +kernel)
private theorem row2834 : Covered 2834 2835 :=
  one (certified_pair (j:=2834) (d:=69) p128640893 p128641031 (by decide +kernel))
private theorem p4291057 : Nat.Prime 4291057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p128731711 : Nat.Prime 128731711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4291057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4291057 .nil)))) (by decide +kernel)
private theorem p128731717 : Nat.Prime 128731717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (31, 2), (61, 2)]) (.cons p2 (.cons p3 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem row2835 : Covered 2835 2836 :=
  one (certified_pair (j:=2835) (d:=3) p128731711 p128731717 (by decide +kernel))
private theorem p15971 : Nat.Prime 15971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p1597 .nil))) (by decide +kernel)
private theorem p128822087 : Nat.Prime 128822087 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (109, 1), (15971, 1)]) (.cons p2 (.cons p37 (.cons p109 (.cons p15971 .nil)))) (by decide +kernel)
private theorem p1400249 : Nat.Prime 1400249 :=
  certified_prime (a:=3) (f:=[(2, 3), (383, 1), (457, 1)]) (.cons p2 (.cons p383 (.cons p457 .nil))) (by decide +kernel)
private theorem p128822909 : Nat.Prime 128822909 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1400249, 1)]) (.cons p2 (.cons p23 (.cons p1400249 .nil))) (by decide +kernel)
private theorem row2836 : Covered 2836 2837 :=
  one (certified_pair (j:=2836) (d:=411) p128822087 p128822909 (by decide +kernel))
private theorem p11597 : Nat.Prime 11597 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p223 .nil))) (by decide +kernel)
private theorem p162359 : Nat.Prime 162359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11597, 1)]) (.cons p2 (.cons p7 (.cons p11597 .nil))) (by decide +kernel)
private theorem p128913047 : Nat.Prime 128913047 :=
  certified_prime (a:=5) (f:=[(2, 1), (397, 1), (162359, 1)]) (.cons p2 (.cons p397 (.cons p162359 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p128913581 : Nat.Prime 128913581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (659, 1), (9781, 1)]) (.cons p2 (.cons p5 (.cons p659 (.cons p9781 .nil)))) (by decide +kernel)
private theorem row2837 : Covered 2837 2838 :=
  one (certified_pair (j:=2837) (d:=267) p128913047 p128913581 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p21500671 : Nat.Prime 21500671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (61, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p61 (.cons p379 .nil)))))) (by decide +kernel)
private theorem p129004027 : Nat.Prime 129004027 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (21500671, 1)]) (.cons p2 (.cons p3 (.cons p21500671 .nil))) (by decide +kernel)
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p129004297 : Nat.Prime 129004297 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (29, 1), (10903, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p10903 .nil))))) (by decide +kernel)
private theorem row2838 : Covered 2838 2839 :=
  one (certified_pair (j:=2838) (d:=135) p129004027 p129004297 (by decide +kernel))
private theorem p3227369 : Nat.Prime 3227369 :=
  certified_prime (a:=3) (f:=[(2, 3), (569, 1), (709, 1)]) (.cons p2 (.cons p569 (.cons p709 .nil))) (by decide +kernel)
private theorem p6454739 : Nat.Prime 6454739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3227369, 1)]) (.cons p2 (.cons p3227369 .nil)) (by decide +kernel)
private theorem p129094781 : Nat.Prime 129094781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6454739, 1)]) (.cons p2 (.cons p5 (.cons p6454739 .nil))) (by decide +kernel)
private theorem p658649 : Nat.Prime 658649 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (29, 1), (167, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1317299 : Nat.Prime 1317299 :=
  certified_prime (a:=2) (f:=[(2, 1), (658649, 1)]) (.cons p2 (.cons p658649 .nil)) (by decide +kernel)
private theorem p129095303 : Nat.Prime 129095303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (1317299, 1)]) (.cons p2 (.cons p7 (.cons p1317299 .nil))) (by decide +kernel)
private theorem row2839 : Covered 2839 2840 :=
  one (certified_pair (j:=2839) (d:=261) p129094781 p129095303 (by decide +kernel))
private theorem p15427 : Nat.Prime 15427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p129185699 : Nat.Prime 129185699 :=
  certified_prime (a:=6) (f:=[(2, 1), (53, 1), (79, 1), (15427, 1)]) (.cons p2 (.cons p53 (.cons p79 (.cons p15427 .nil)))) (by decide +kernel)
private theorem p4037069 : Nat.Prime 4037069 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (4651, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p4651 .nil)))) (by decide +kernel)
private theorem p129186209 : Nat.Prime 129186209 :=
  certified_prime (a:=3) (f:=[(2, 5), (4037069, 1)]) (.cons p2 (.cons p4037069 .nil)) (by decide +kernel)
private theorem row2840 : Covered 2840 2841 :=
  one (certified_pair (j:=2840) (d:=255) p129185699 p129186209 (by decide +kernel))
private theorem p32303 : Nat.Prime 32303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p31 (.cons p521 .nil))) (by decide +kernel)
private theorem p129276607 : Nat.Prime 129276607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (32303, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p32303 .nil))))) (by decide +kernel)
private theorem p119701 : Nat.Prime 119701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1197011 : Nat.Prime 1197011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (119701, 1)]) (.cons p2 (.cons p5 (.cons p119701 .nil))) (by decide +kernel)
private theorem p129277189 : Nat.Prime 129277189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1197011, 1)]) (.cons p2 (.cons p3 (.cons p1197011 .nil))) (by decide +kernel)
private theorem row2841 : Covered 2841 2842 :=
  one (certified_pair (j:=2841) (d:=291) p129276607 p129277189 (by decide +kernel))
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p6468389 : Nat.Prime 6468389 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (10853, 1)]) (.cons p2 (.cons p149 (.cons p10853 .nil))) (by decide +kernel)
private theorem p129367781 : Nat.Prime 129367781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6468389, 1)]) (.cons p2 (.cons p5 (.cons p6468389 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p710813 : Nat.Prime 710813 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (2141, 1)]) (.cons p2 (.cons p83 (.cons p2141 .nil))) (by decide +kernel)
private theorem p129367967 : Nat.Prime 129367967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (710813, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p710813 .nil)))) (by decide +kernel)
private theorem row2842 : Covered 2842 2843 :=
  one (certified_pair (j:=2842) (d:=93) p129367781 p129367967 (by decide +kernel))
private theorem p39397 : Nat.Prime 39397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p129458543 : Nat.Prime 129458543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (53, 1), (39397, 1)]) (.cons p2 (.cons p31 (.cons p53 (.cons p39397 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p129459221 : Nat.Prime 129459221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (353, 1), (1667, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p353 (.cons p1667 .nil))))) (by decide +kernel)
private theorem row2843 : Covered 2843 2844 :=
  one (certified_pair (j:=2843) (d:=339) p129458543 p129459221 (by decide +kernel))
private theorem p129549337 : Nat.Prime 129549337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (110161, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p110161 .nil)))) (by decide +kernel)
private theorem p635051 : Nat.Prime 635051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (977, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p977 .nil)))) (by decide +kernel)
private theorem p1270103 : Nat.Prime 1270103 :=
  certified_prime (a:=5) (f:=[(2, 1), (635051, 1)]) (.cons p2 (.cons p635051 .nil)) (by decide +kernel)
private theorem p129550507 : Nat.Prime 129550507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (1270103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1270103 .nil)))) (by decide +kernel)
private theorem row2844 : Covered 2844 2845 :=
  one (certified_pair (j:=2844) (d:=585) p129549337 p129550507 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p19559 : Nat.Prime 19559 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p39119 : Nat.Prime 39119 :=
  certified_prime (a:=11) (f:=[(2, 1), (19559, 1)]) (.cons p2 (.cons p19559 .nil)) (by decide +kernel)
private theorem p129640367 : Nat.Prime 129640367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1657, 1), (39119, 1)]) (.cons p2 (.cons p1657 (.cons p39119 .nil))) (by decide +kernel)
private theorem p6482081 : Nat.Prime 6482081 :=
  certified_prime (a:=13) (f:=[(2, 5), (5, 1), (11, 1), (29, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p127 .nil))))) (by decide +kernel)
private theorem p129641621 : Nat.Prime 129641621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6482081, 1)]) (.cons p2 (.cons p5 (.cons p6482081 .nil))) (by decide +kernel)
private theorem row2845 : Covered 2845 2846 :=
  one (certified_pair (j:=2845) (d:=627) p129640367 p129641621 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p968147 : Nat.Prime 968147 :=
  certified_prime (a:=2) (f:=[(2, 1), (367, 1), (1319, 1)]) (.cons p2 (.cons p367 (.cons p1319 .nil))) (by decide +kernel)
private theorem p129731699 : Nat.Prime 129731699 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (968147, 1)]) (.cons p2 (.cons p67 (.cons p968147 .nil))) (by decide +kernel)
private theorem p13099 : Nat.Prime 13099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p129732497 : Nat.Prime 129732497 :=
  certified_prime (a:=3) (f:=[(2, 4), (619, 1), (13099, 1)]) (.cons p2 (.cons p619 (.cons p13099 .nil))) (by decide +kernel)
private theorem row2846 : Covered 2846 2847 :=
  one (certified_pair (j:=2846) (d:=399) p129731699 p129732497 (by decide +kernel))
private theorem p1803097 : Nat.Prime 1803097 :=
  certified_prime (a:=35) (f:=[(2, 3), (3, 2), (79, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p317 .nil)))) (by decide +kernel)
private theorem p10818583 : Nat.Prime 10818583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1803097, 1)]) (.cons p2 (.cons p3 (.cons p1803097 .nil))) (by decide +kernel)
private theorem p129822997 : Nat.Prime 129822997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10818583, 1)]) (.cons p2 (.cons p3 (.cons p10818583 .nil))) (by decide +kernel)
private theorem p51517 : Nat.Prime 51517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p206069 : Nat.Prime 206069 :=
  certified_prime (a:=2) (f:=[(2, 2), (51517, 1)]) (.cons p2 (.cons p51517 .nil)) (by decide +kernel)
private theorem p129823471 : Nat.Prime 129823471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (206069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p206069 .nil))))) (by decide +kernel)
private theorem row2847 : Covered 2847 2848 :=
  one (certified_pair (j:=2847) (d:=237) p129822997 p129823471 (by decide +kernel))
private theorem p5413097 : Nat.Prime 5413097 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (23, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p31 (.cons p73 .nil))))) (by decide +kernel)
private theorem p32478583 : Nat.Prime 32478583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5413097, 1)]) (.cons p2 (.cons p3 (.cons p5413097 .nil))) (by decide +kernel)
private theorem p129914333 : Nat.Prime 129914333 :=
  certified_prime (a:=2) (f:=[(2, 2), (32478583, 1)]) (.cons p2 (.cons p32478583 .nil)) (by decide +kernel)
private theorem p1855921 : Nat.Prime 1855921 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p129914471 : Nat.Prime 129914471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1855921, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1855921 .nil)))) (by decide +kernel)
private theorem row2848 : Covered 2848 2849 :=
  one (certified_pair (j:=2848) (d:=69) p129914333 p129914471 (by decide +kernel))
private theorem p37991 : Nat.Prime 37991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p131 .nil)))) (by decide +kernel)
private theorem p130005203 : Nat.Prime 130005203 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (59, 1), (37991, 1)]) (.cons p2 (.cons p29 (.cons p59 (.cons p37991 .nil)))) (by decide +kernel)
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p65003 : Nat.Prime 65003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4643, 1)]) (.cons p2 (.cons p7 (.cons p4643 .nil))) (by decide +kernel)
private theorem p130006001 : Nat.Prime 130006001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (65003, 1)]) (.cons p2 (.cons p5 (.cons p65003 .nil))) (by decide +kernel)
private theorem row2849 : Covered 2849 2850 :=
  one (certified_pair (j:=2849) (d:=399) p130005203 p130006001 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p15131 : Nat.Prime 15131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p130096339 : Nat.Prime 130096339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1433, 1), (15131, 1)]) (.cons p2 (.cons p3 (.cons p1433 (.cons p15131 .nil)))) (by decide +kernel)
private theorem p130097329 : Nat.Prime 130097329 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (17, 1), (31, 1), (37, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p37 (.cons p139 .nil)))))) (by decide +kernel)
private theorem row2850 : Covered 2850 2851 :=
  one (certified_pair (j:=2850) (d:=495) p130096339 p130097329 (by decide +kernel))
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p130187723 : Nat.Prime 130187723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1823, 1), (5101, 1)]) (.cons p2 (.cons p7 (.cons p1823 (.cons p5101 .nil)))) (by decide +kernel)
private theorem p32353 : Nat.Prime 32353 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p130188473 : Nat.Prime 130188473 :=
  certified_prime (a:=3) (f:=[(2, 3), (503, 1), (32353, 1)]) (.cons p2 (.cons p503 (.cons p32353 .nil))) (by decide +kernel)
private theorem row2851 : Covered 2851 2852 :=
  one (certified_pair (j:=2851) (d:=375) p130187723 p130188473 (by decide +kernel))
private theorem p130278977 : Nat.Prime 130278977 :=
  certified_prime (a:=3) (f:=[(2, 6), (41, 1), (131, 1), (379, 1)]) (.cons p2 (.cons p41 (.cons p131 (.cons p379 .nil)))) (by decide +kernel)
private theorem p31019 : Nat.Prime 31019 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1193, 1)]) (.cons p2 (.cons p13 (.cons p1193 .nil))) (by decide +kernel)
private theorem p13027981 : Nat.Prime 13027981 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (31019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31019 .nil))))) (by decide +kernel)
private theorem p130279811 : Nat.Prime 130279811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13027981, 1)]) (.cons p2 (.cons p5 (.cons p13027981 .nil))) (by decide +kernel)
private theorem row2852 : Covered 2852 2853 :=
  one (certified_pair (j:=2852) (d:=417) p130278977 p130279811 (by decide +kernel))
private theorem p31219 : Nat.Prime 31219 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10864213 : Nat.Prime 10864213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (31219, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31219 .nil)))) (by decide +kernel)
private theorem p130370557 : Nat.Prime 130370557 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (10864213, 1)]) (.cons p2 (.cons p3 (.cons p10864213 .nil))) (by decide +kernel)
private theorem p13241 : Nat.Prime 13241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p331 .nil))) (by decide +kernel)
private theorem p130370887 : Nat.Prime 130370887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (547, 1), (13241, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p13241 .nil)))) (by decide +kernel)
private theorem row2853 : Covered 2853 2854 :=
  one (certified_pair (j:=2853) (d:=165) p130370557 p130370887 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p130461521 : Nat.Prime 130461521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 2), (23, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p1447 .nil))))) (by decide +kernel)
private theorem p918751 : Nat.Prime 918751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 5), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p130462643 : Nat.Prime 130462643 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (918751, 1)]) (.cons p2 (.cons p71 (.cons p918751 .nil))) (by decide +kernel)
private theorem row2854 : Covered 2854 2855 :=
  one (certified_pair (j:=2854) (d:=561) p130461521 p130462643 (by decide +kernel))
private theorem p130553417 : Nat.Prime 130553417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1), (43987, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p43987 .nil)))) (by decide +kernel)
private theorem p126751 : Nat.Prime 126751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p130553531 : Nat.Prime 130553531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (126751, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p126751 .nil)))) (by decide +kernel)
private theorem row2855 : Covered 2855 2856 :=
  one (certified_pair (j:=2855) (d:=57) p130553417 p130553531 (by decide +kernel))
private theorem p130644763 : Nat.Prime 130644763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (59, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p1277 .nil))))) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p130645033 : Nat.Prime 130645033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (97, 1), (8017, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p8017 .nil))))) (by decide +kernel)
private theorem row2856 : Covered 2856 2857 :=
  one (certified_pair (j:=2856) (d:=135) p130644763 p130645033 (by decide +kernel))
private theorem p110233 : Nat.Prime 110233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p130736339 : Nat.Prime 130736339 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1), (110233, 1)]) (.cons p2 (.cons p593 (.cons p110233 .nil))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1167289 : Nat.Prime 1167289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p130736369 : Nat.Prime 130736369 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1167289, 1)]) (.cons p2 (.cons p7 (.cons p1167289 .nil))) (by decide +kernel)
private theorem row2857 : Covered 2857 2858 :=
  one (certified_pair (j:=2857) (d:=15) p130736339 p130736369 (by decide +kernel))
private theorem p147661 : Nat.Prime 147661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p107 .nil))))) (by decide +kernel)
private theorem p130827647 : Nat.Prime 130827647 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1), (147661, 1)]) (.cons p2 (.cons p443 (.cons p147661 .nil))) (by decide +kernel)
private theorem p56783 : Nat.Prime 56783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p89 .nil)))) (by decide +kernel)
private theorem p32707009 : Nat.Prime 32707009 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (56783, 1)]) (.cons p2 (.cons p3 (.cons p56783 .nil))) (by decide +kernel)
private theorem p130828037 : Nat.Prime 130828037 :=
  certified_prime (a:=2) (f:=[(2, 2), (32707009, 1)]) (.cons p2 (.cons p32707009 .nil)) (by decide +kernel)
private theorem row2858 : Covered 2858 2859 :=
  one (certified_pair (j:=2858) (d:=195) p130827647 p130828037 (by decide +kernel))
private theorem p82651 : Nat.Prime 82651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7273289 : Nat.Prime 7273289 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (82651, 1)]) (.cons p2 (.cons p11 (.cons p82651 .nil))) (by decide +kernel)
private theorem p130919203 : Nat.Prime 130919203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7273289, 1)]) (.cons p2 (.cons p3 (.cons p7273289 .nil))) (by decide +kernel)
private theorem p130919521 : Nat.Prime 130919521 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (43, 1), (6343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p6343 .nil))))) (by decide +kernel)
private theorem row2859 : Covered 2859 2860 :=
  one (certified_pair (j:=2859) (d:=159) p130919203 p130919521 (by decide +kernel))
private theorem p102673 : Nat.Prime 102673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p131010749 : Nat.Prime 131010749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (102673, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p102673 .nil)))) (by decide +kernel)
private theorem p131011079 : Nat.Prime 131011079 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (433, 1), (809, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p433 (.cons p809 .nil))))) (by decide +kernel)
private theorem row2860 : Covered 2860 2861 :=
  one (certified_pair (j:=2860) (d:=165) p131010749 p131011079 (by decide +kernel))
private theorem p103393 : Nat.Prime 103393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p65551163 : Nat.Prime 65551163 :=
  certified_prime (a:=2) (f:=[(2, 1), (317, 1), (103393, 1)]) (.cons p2 (.cons p317 (.cons p103393 .nil))) (by decide +kernel)
private theorem p131102327 : Nat.Prime 131102327 :=
  certified_prime (a:=5) (f:=[(2, 1), (65551163, 1)]) (.cons p2 (.cons p65551163 .nil)) (by decide +kernel)
private theorem p1425029 : Nat.Prime 1425029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (139, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p233 .nil)))) (by decide +kernel)
private theorem p131102669 : Nat.Prime 131102669 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1425029, 1)]) (.cons p2 (.cons p23 (.cons p1425029 .nil))) (by decide +kernel)
private theorem row2861 : Covered 2861 2862 :=
  one (certified_pair (j:=2861) (d:=171) p131102327 p131102669 (by decide +kernel))
private theorem p2186563 : Nat.Prime 2186563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (79, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p659 .nil))))) (by decide +kernel)
private theorem p131193781 : Nat.Prime 131193781 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (5, 1), (2186563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2186563 .nil)))) (by decide +kernel)
private theorem p21865741 : Nat.Prime 21865741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (17, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p131194447 : Nat.Prime 131194447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (21865741, 1)]) (.cons p2 (.cons p3 (.cons p21865741 .nil))) (by decide +kernel)
private theorem row2862 : Covered 2862 2863 :=
  one (certified_pair (j:=2862) (d:=333) p131193781 p131194447 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p131285417 : Nat.Prime 131285417 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (163, 1), (1213, 1)]) (.cons p2 (.cons p83 (.cons p163 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p131286107 : Nat.Prime 131286107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1861, 1), (5039, 1)]) (.cons p2 (.cons p7 (.cons p1861 (.cons p5039 .nil)))) (by decide +kernel)
private theorem row2863 : Covered 2863 2864 :=
  one (certified_pair (j:=2863) (d:=345) p131285417 p131286107 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p131377073 : Nat.Prime 131377073 :=
  certified_prime (a:=3) (f:=[(2, 4), (1117, 1), (7351, 1)]) (.cons p2 (.cons p1117 (.cons p7351 .nil))) (by decide +kernel)
private theorem p131377811 : Nat.Prime 131377811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (199, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p199 (.cons p617 .nil))))) (by decide +kernel)
private theorem row2864 : Covered 2864 2865 :=
  one (certified_pair (j:=2864) (d:=369) p131377073 p131377811 (by decide +kernel))
private theorem p608653 : Nat.Prime 608653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p131469049 : Nat.Prime 131469049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (608653, 1)]) (.cons p2 (.cons p3 (.cons p608653 .nil))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p39409 : Nat.Prime 39409 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p821 .nil))) (by decide +kernel)
private theorem p157637 : Nat.Prime 157637 :=
  certified_prime (a:=2) (f:=[(2, 2), (39409, 1)]) (.cons p2 (.cons p39409 .nil)) (by decide +kernel)
private theorem p131469259 : Nat.Prime 131469259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (139, 1), (157637, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p157637 .nil)))) (by decide +kernel)
private theorem row2865 : Covered 2865 2866 :=
  one (certified_pair (j:=2865) (d:=105) p131469049 p131469259 (by decide +kernel))
private theorem p79349 : Nat.Prime 79349 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (239, 1)]) (.cons p2 (.cons p83 (.cons p239 .nil))) (by decide +kernel)
private theorem p131560643 : Nat.Prime 131560643 :=
  certified_prime (a:=2) (f:=[(2, 1), (829, 1), (79349, 1)]) (.cons p2 (.cons p829 (.cons p79349 .nil))) (by decide +kernel)
private theorem p10651 : Nat.Prime 10651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p131561153 : Nat.Prime 131561153 :=
  certified_prime (a:=3) (f:=[(2, 6), (193, 1), (10651, 1)]) (.cons p2 (.cons p193 (.cons p10651 .nil))) (by decide +kernel)
private theorem row2866 : Covered 2866 2867 :=
  one (certified_pair (j:=2866) (d:=255) p131560643 p131561153 (by decide +kernel))
private theorem p13829 : Nat.Prime 13829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3457, 1)]) (.cons p2 (.cons p3457 .nil)) (by decide +kernel)
private theorem p276581 : Nat.Prime 276581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13829, 1)]) (.cons p2 (.cons p5 (.cons p13829 .nil))) (by decide +kernel)
private theorem p131652557 : Nat.Prime 131652557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (276581, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p276581 .nil)))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p13165279 : Nat.Prime 13165279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (167, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 (.cons p1877 .nil))))) (by decide +kernel)
private theorem p131652791 : Nat.Prime 131652791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13165279, 1)]) (.cons p2 (.cons p5 (.cons p13165279 .nil))) (by decide +kernel)
private theorem row2867 : Covered 2867 2868 :=
  one (certified_pair (j:=2867) (d:=117) p131652557 p131652791 (by decide +kernel))
private theorem p16787 : Nat.Prime 16787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3659567 : Nat.Prime 3659567 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (16787, 1)]) (.cons p2 (.cons p109 (.cons p16787 .nil))) (by decide +kernel)
private theorem p131744413 : Nat.Prime 131744413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3659567, 1)]) (.cons p2 (.cons p3 (.cons p3659567 .nil))) (by decide +kernel)
private theorem p12547 : Nat.Prime 12547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p125471 : Nat.Prime 125471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (12547, 1)]) (.cons p2 (.cons p5 (.cons p12547 .nil))) (by decide +kernel)
private theorem p131744551 : Nat.Prime 131744551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (125471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p125471 .nil))))) (by decide +kernel)
private theorem row2868 : Covered 2868 2869 :=
  one (certified_pair (j:=2868) (d:=69) p131744413 p131744551 (by decide +kernel))
private theorem p7883 : Nat.Prime 7883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p563 .nil))) (by decide +kernel)
private theorem p131835293 : Nat.Prime 131835293 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (113, 1), (7883, 1)]) (.cons p2 (.cons p37 (.cons p113 (.cons p7883 .nil)))) (by decide +kernel)
private theorem p56101 : Nat.Prime 56101 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p131837351 : Nat.Prime 131837351 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (47, 1), (56101, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p56101 .nil)))) (by decide +kernel)
private theorem row2869 : Covered 2869 2870 :=
  one (certified_pair (j:=2869) (d:=1029) p131835293 p131837351 (by decide +kernel))
private theorem p14281 : Nat.Prime 14281 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p131927879 : Nat.Prime 131927879 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (149, 1), (14281, 1)]) (.cons p2 (.cons p31 (.cons p149 (.cons p14281 .nil)))) (by decide +kernel)
private theorem p29033 : Nat.Prime 29033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (191, 1)]) (.cons p2 (.cons p19 (.cons p191 .nil))) (by decide +kernel)
private theorem p58067 : Nat.Prime 58067 :=
  certified_prime (a:=2) (f:=[(2, 1), (29033, 1)]) (.cons p2 (.cons p29033 .nil)) (by decide +kernel)
private theorem p464537 : Nat.Prime 464537 :=
  certified_prime (a:=3) (f:=[(2, 3), (58067, 1)]) (.cons p2 (.cons p58067 .nil)) (by decide +kernel)
private theorem p131928509 : Nat.Prime 131928509 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (464537, 1)]) (.cons p2 (.cons p71 (.cons p464537 .nil))) (by decide +kernel)
private theorem row2870 : Covered 2870 2871 :=
  one (certified_pair (j:=2870) (d:=315) p131927879 p131928509 (by decide +kernel))
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p132019903 : Nat.Prime 132019903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (79, 1), (4421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p4421 .nil))))) (by decide +kernel)
private theorem p132020293 : Nat.Prime 132020293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (409, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p409 (.cons p727 .nil))))) (by decide +kernel)
private theorem row2871 : Covered 2871 2872 :=
  one (certified_pair (j:=2871) (d:=195) p132019903 p132020293 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p42727 : Nat.Prime 42727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7121, 1)]) (.cons p2 (.cons p3 (.cons p7121 .nil))) (by decide +kernel)
private theorem p66055943 : Nat.Prime 66055943 :=
  certified_prime (a:=5) (f:=[(2, 1), (773, 1), (42727, 1)]) (.cons p2 (.cons p773 (.cons p42727 .nil))) (by decide +kernel)
private theorem p132111887 : Nat.Prime 132111887 :=
  certified_prime (a:=5) (f:=[(2, 1), (66055943, 1)]) (.cons p2 (.cons p66055943 .nil)) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p16981 : Nat.Prime 16981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p132112181 : Nat.Prime 132112181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (389, 1), (16981, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p16981 .nil)))) (by decide +kernel)
private theorem row2872 : Covered 2872 2873 :=
  one (certified_pair (j:=2872) (d:=147) p132111887 p132112181 (by decide +kernel))
private theorem p516421 : Nat.Prime 516421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p151 .nil))))) (by decide +kernel)
private theorem p132203777 : Nat.Prime 132203777 :=
  certified_prime (a:=3) (f:=[(2, 8), (516421, 1)]) (.cons p2 (.cons p516421 .nil)) (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10343 : Nat.Prime 10343 :=
  certified_prime (a:=5) (f:=[(2, 1), (5171, 1)]) (.cons p2 (.cons p5171 .nil)) (by decide +kernel)
private theorem p132204227 : Nat.Prime 132204227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (83, 1), (10343, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p83 (.cons p10343 .nil))))) (by decide +kernel)
private theorem row2873 : Covered 2873 2874 :=
  one (certified_pair (j:=2873) (d:=225) p132203777 p132204227 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p132295621 : Nat.Prime 132295621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1181, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1181 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p204161 : Nat.Prime 204161 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2449933 : Nat.Prime 2449933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (204161, 1)]) (.cons p2 (.cons p3 (.cons p204161 .nil))) (by decide +kernel)
private theorem p132296383 : Nat.Prime 132296383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2449933, 1)]) (.cons p2 (.cons p3 (.cons p2449933 .nil))) (by decide +kernel)
private theorem row2874 : Covered 2874 2875 :=
  one (certified_pair (j:=2874) (d:=381) p132295621 p132296383 (by decide +kernel))
private theorem p14593 : Nat.Prime 14593 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p788023 : Nat.Prime 788023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (14593, 1)]) (.cons p2 (.cons p3 (.cons p14593 .nil))) (by decide +kernel)
private theorem p33096967 : Nat.Prime 33096967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (788023, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p788023 .nil)))) (by decide +kernel)
private theorem p132387869 : Nat.Prime 132387869 :=
  certified_prime (a:=2) (f:=[(2, 2), (33096967, 1)]) (.cons p2 (.cons p33096967 .nil)) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p66194099 : Nat.Prime 66194099 :=
  certified_prime (a:=2) (f:=[(2, 1), (4567, 1), (7247, 1)]) (.cons p2 (.cons p4567 (.cons p7247 .nil))) (by decide +kernel)
private theorem p132388199 : Nat.Prime 132388199 :=
  certified_prime (a:=11) (f:=[(2, 1), (66194099, 1)]) (.cons p2 (.cons p66194099 .nil)) (by decide +kernel)
private theorem row2875 : Covered 2875 2876 :=
  one (certified_pair (j:=2875) (d:=165) p132387869 p132388199 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p132479909 : Nat.Prime 132479909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (109, 1), (1201, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p109 (.cons p1201 .nil))))) (by decide +kernel)
private theorem p132480287 : Nat.Prime 132480287 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (101, 1), (173, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p173 (.cons p223 .nil))))) (by decide +kernel)
private theorem row2876 : Covered 2876 2877 :=
  one (certified_pair (j:=2876) (d:=189) p132479909 p132480287 (by decide +kernel))
private theorem p73651 : Nat.Prime 73651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p736511 : Nat.Prime 736511 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (73651, 1)]) (.cons p2 (.cons p5 (.cons p73651 .nil))) (by decide +kernel)
private theorem p1473023 : Nat.Prime 1473023 :=
  certified_prime (a:=5) (f:=[(2, 1), (736511, 1)]) (.cons p2 (.cons p736511 .nil)) (by decide +kernel)
private theorem p132572071 : Nat.Prime 132572071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1473023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1473023 .nil)))) (by decide +kernel)
private theorem p920641 : Nat.Prime 920641 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p137 .nil))))) (by decide +kernel)
private theorem p11047693 : Nat.Prime 11047693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (920641, 1)]) (.cons p2 (.cons p3 (.cons p920641 .nil))) (by decide +kernel)
private theorem p132572317 : Nat.Prime 132572317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11047693, 1)]) (.cons p2 (.cons p3 (.cons p11047693 .nil))) (by decide +kernel)
private theorem row2877 : Covered 2877 2878 :=
  one (certified_pair (j:=2877) (d:=123) p132572071 p132572317 (by decide +kernel))
private theorem p132664043 : Nat.Prime 132664043 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (251, 1), (1987, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p251 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p39019 : Nat.Prime 39019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p929 .nil)))) (by decide +kernel)
private theorem p132664601 : Nat.Prime 132664601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (39019, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p39019 .nil)))) (by decide +kernel)
private theorem row2878 : Covered 2878 2879 :=
  one (certified_pair (j:=2878) (d:=279) p132664043 p132664601 (by decide +kernel))
private theorem p2370647 : Nat.Prime 2370647 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (14281, 1)]) (.cons p2 (.cons p83 (.cons p14281 .nil))) (by decide +kernel)
private theorem p132756233 : Nat.Prime 132756233 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2370647, 1)]) (.cons p2 (.cons p7 (.cons p2370647 .nil))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p132756731 : Nat.Prime 132756731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2389, 1), (5557, 1)]) (.cons p2 (.cons p5 (.cons p2389 (.cons p5557 .nil)))) (by decide +kernel)
private theorem row2879 : Covered 2879 2880 :=
  one (certified_pair (j:=2879) (d:=249) p132756233 p132756731 (by decide +kernel))
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p132848479 : Nat.Prime 132848479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (29, 1), (12119, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p12119 .nil))))) (by decide +kernel)
private theorem p132848869 : Nat.Prime 132848869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1747, 1), (6337, 1)]) (.cons p2 (.cons p3 (.cons p1747 (.cons p6337 .nil)))) (by decide +kernel)
private theorem row2880 : Covered 2880 2881 :=
  one (certified_pair (j:=2880) (d:=195) p132848479 p132848869 (by decide +kernel))
private theorem p55717 : Nat.Prime 55717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4643, 1)]) (.cons p2 (.cons p3 (.cons p4643 .nil))) (by decide +kernel)
private theorem p132940763 : Nat.Prime 132940763 :=
  certified_prime (a:=2) (f:=[(2, 1), (1193, 1), (55717, 1)]) (.cons p2 (.cons p1193 (.cons p55717 .nil))) (by decide +kernel)
private theorem p1186973 : Nat.Prime 1186973 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (67, 1), (103, 1)]) (.cons p2 (.cons p43 (.cons p67 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2373947 : Nat.Prime 2373947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1186973, 1)]) (.cons p2 (.cons p1186973 .nil)) (by decide +kernel)
private theorem p132941033 : Nat.Prime 132941033 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (2373947, 1)]) (.cons p2 (.cons p7 (.cons p2373947 .nil))) (by decide +kernel)
private theorem row2881 : Covered 2881 2882 :=
  one (certified_pair (j:=2881) (d:=135) p132940763 p132941033 (by decide +kernel))
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p133032929 : Nat.Prime 133032929 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (89, 1), (6673, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p6673 .nil)))) (by decide +kernel)
private theorem p593899 : Nat.Prime 593899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 .nil)))) (by decide +kernel)
private theorem p66516689 : Nat.Prime 66516689 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (593899, 1)]) (.cons p2 (.cons p7 (.cons p593899 .nil))) (by decide +kernel)
private theorem p133033379 : Nat.Prime 133033379 :=
  certified_prime (a:=2) (f:=[(2, 1), (66516689, 1)]) (.cons p2 (.cons p66516689 .nil)) (by decide +kernel)
private theorem row2882 : Covered 2882 2883 :=
  one (certified_pair (j:=2882) (d:=225) p133032929 p133033379 (by decide +kernel))
private theorem p7395847 : Nat.Prime 7395847 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (557, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p2213 .nil)))) (by decide +kernel)
private theorem p133125247 : Nat.Prime 133125247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7395847, 1)]) (.cons p2 (.cons p3 (.cons p7395847 .nil))) (by decide +kernel)
private theorem p1584829 : Nat.Prime 1584829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p331 .nil))))) (by decide +kernel)
private theorem p133125637 : Nat.Prime 133125637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1584829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1584829 .nil)))) (by decide +kernel)
private theorem row2883 : Covered 2883 2884 :=
  one (certified_pair (j:=2883) (d:=195) p133125247 p133125637 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p133217297 : Nat.Prime 133217297 :=
  certified_prime (a:=3) (f:=[(2, 4), (2081, 1), (4001, 1)]) (.cons p2 (.cons p2081 (.cons p4001 .nil))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p133218227 : Nat.Prime 133218227 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (211, 1), (3547, 1)]) (.cons p2 (.cons p89 (.cons p211 (.cons p3547 .nil)))) (by decide +kernel)
private theorem row2884 : Covered 2884 2885 :=
  one (certified_pair (j:=2884) (d:=465) p133217297 p133218227 (by decide +kernel))
private theorem p133309991 : Nat.Prime 133309991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (727, 1), (1667, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p727 (.cons p1667 .nil))))) (by decide +kernel)
private theorem p709097 : Nat.Prime 709097 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 1), (587, 1)]) (.cons p2 (.cons p151 (.cons p587 .nil))) (by decide +kernel)
private theorem p133310237 : Nat.Prime 133310237 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (709097, 1)]) (.cons p2 (.cons p47 (.cons p709097 .nil))) (by decide +kernel)
private theorem row2885 : Covered 2885 2886 :=
  one (certified_pair (j:=2885) (d:=123) p133309991 p133310237 (by decide +kernel))
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p67993 : Nat.Prime 67993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p2833 .nil))) (by decide +kernel)
private theorem p133402267 : Nat.Prime 133402267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (109, 1), (67993, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p67993 .nil)))) (by decide +kernel)
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p5558447 : Nat.Prime 5558447 :=
  certified_prime (a:=5) (f:=[(2, 1), (373, 1), (7451, 1)]) (.cons p2 (.cons p373 (.cons p7451 .nil))) (by decide +kernel)
private theorem p133402729 : Nat.Prime 133402729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5558447, 1)]) (.cons p2 (.cons p3 (.cons p5558447 .nil))) (by decide +kernel)
private theorem row2886 : Covered 2886 2887 :=
  one (certified_pair (j:=2886) (d:=231) p133402267 p133402729 (by decide +kernel))
private theorem p1334947 : Nat.Prime 1334947 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (271, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p821 .nil)))) (by decide +kernel)
private theorem p133494701 : Nat.Prime 133494701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1334947, 1)]) (.cons p2 (.cons p5 (.cons p1334947 .nil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p133495127 : Nat.Prime 133495127 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (313, 1), (1993, 1)]) (.cons p2 (.cons p107 (.cons p313 (.cons p1993 .nil)))) (by decide +kernel)
private theorem row2887 : Covered 2887 2888 :=
  one (certified_pair (j:=2887) (d:=213) p133494701 p133495127 (by decide +kernel))
private theorem p14797 : Nat.Prime 14797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p133587317 : Nat.Prime 133587317 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1), (14797, 1)]) (.cons p2 (.cons p37 (.cons p61 (.cons p14797 .nil)))) (by decide +kernel)
private theorem p76423 : Nat.Prime 76423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (47, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p271 .nil)))) (by decide +kernel)
private theorem p66793703 : Nat.Prime 66793703 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (76423, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p76423 .nil)))) (by decide +kernel)
private theorem p133587407 : Nat.Prime 133587407 :=
  certified_prime (a:=5) (f:=[(2, 1), (66793703, 1)]) (.cons p2 (.cons p66793703 .nil)) (by decide +kernel)
private theorem row2888 : Covered 2888 2889 :=
  one (certified_pair (j:=2888) (d:=45) p133587317 p133587407 (by decide +kernel))
private theorem p14173 : Nat.Prime 14173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p1181 .nil))) (by decide +kernel)
private theorem p133679737 : Nat.Prime 133679737 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (131, 1), (14173, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p14173 .nil)))) (by decide +kernel)
private theorem p21929 : Nat.Prime 21929 :=
  certified_prime (a:=3) (f:=[(2, 3), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p175433 : Nat.Prime 175433 :=
  certified_prime (a:=3) (f:=[(2, 3), (21929, 1)]) (.cons p2 (.cons p21929 .nil)) (by decide +kernel)
private theorem p133679947 : Nat.Prime 133679947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (175433, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p175433 .nil)))) (by decide +kernel)
private theorem row2889 : Covered 2889 2890 :=
  one (certified_pair (j:=2889) (d:=105) p133679737 p133679947 (by decide +kernel))
private theorem p140813 : Nat.Prime 140813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p107 .nil)))) (by decide +kernel)
private theorem p133772351 : Nat.Prime 133772351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (19, 1), (140813, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p140813 .nil)))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p133772357 : Nat.Prime 133772357 :=
  certified_prime (a:=2) (f:=[(2, 2), (5783, 2)]) (.cons p2 (.cons p5783 .nil)) (by decide +kernel)
private theorem row2890 : Covered 2890 2891 :=
  one (certified_pair (j:=2890) (d:=3) p133772351 p133772357 (by decide +kernel))
private theorem p93481 : Nat.Prime 93481 :=
  certified_prime (a:=35) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p133864793 : Nat.Prime 133864793 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1), (93481, 1)]) (.cons p2 (.cons p179 (.cons p93481 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p24799 : Nat.Prime 24799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p4133 .nil))) (by decide +kernel)
private theorem p133865003 : Nat.Prime 133865003 :=
  certified_prime (a:=2) (f:=[(2, 1), (2699, 1), (24799, 1)]) (.cons p2 (.cons p2699 (.cons p24799 .nil))) (by decide +kernel)
private theorem row2891 : Covered 2891 2892 :=
  one (certified_pair (j:=2891) (d:=105) p133864793 p133865003 (by decide +kernel))
private theorem p133957387 : Nat.Prime 133957387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (431, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p431 (.cons p557 .nil))))) (by decide +kernel)
private theorem p50741 : Nat.Prime 50741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p101483 : Nat.Prime 101483 :=
  certified_prime (a:=2) (f:=[(2, 1), (50741, 1)]) (.cons p2 (.cons p50741 .nil)) (by decide +kernel)
private theorem p133957561 : Nat.Prime 133957561 :=
  certified_prime (a:=28) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (101483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p101483 .nil))))) (by decide +kernel)
private theorem row2892 : Covered 2892 2893 :=
  one (certified_pair (j:=2892) (d:=87) p133957387 p133957561 (by decide +kernel))
private theorem p9575003 : Nat.Prime 9575003 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (107, 1), (443, 1)]) (.cons p2 (.cons p101 (.cons p107 (.cons p443 .nil)))) (by decide +kernel)
private theorem p134050043 : Nat.Prime 134050043 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (9575003, 1)]) (.cons p2 (.cons p7 (.cons p9575003 .nil))) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p34549 : Nat.Prime 34549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p2879 .nil))) (by decide +kernel)
private theorem p134050121 : Nat.Prime 134050121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (97, 1), (34549, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p34549 .nil)))) (by decide +kernel)
private theorem row2893 : Covered 2893 2894 :=
  one (certified_pair (j:=2893) (d:=39) p134050043 p134050121 (by decide +kernel))
private theorem p1524349 : Nat.Prime 1524349 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p263 .nil))))) (by decide +kernel)
private theorem p134142713 : Nat.Prime 134142713 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1524349, 1)]) (.cons p2 (.cons p11 (.cons p1524349 .nil))) (by decide +kernel)
private theorem p13414273 : Nat.Prime 13414273 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (181, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p193 .nil)))) (by decide +kernel)
private theorem p134142731 : Nat.Prime 134142731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13414273, 1)]) (.cons p2 (.cons p5 (.cons p13414273 .nil))) (by decide +kernel)
private theorem row2894 : Covered 2894 2895 :=
  one (certified_pair (j:=2894) (d:=9) p134142713 p134142731 (by decide +kernel))
private theorem p134235391 : Nat.Prime 134235391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (163, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p163 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p134235397 : Nat.Prime 134235397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1931, 2)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem row2895 : Covered 2895 2896 :=
  one (certified_pair (j:=2895) (d:=3) p134235391 p134235397 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p134327747 : Nat.Prime 134327747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1259, 1), (7621, 1)]) (.cons p2 (.cons p7 (.cons p1259 (.cons p7621 .nil)))) (by decide +kernel)
private theorem p8011 : Nat.Prime 8011 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p134328449 : Nat.Prime 134328449 :=
  certified_prime (a:=3) (f:=[(2, 7), (131, 1), (8011, 1)]) (.cons p2 (.cons p131 (.cons p8011 .nil))) (by decide +kernel)
private theorem row2896 : Covered 2896 2897 :=
  one (certified_pair (j:=2896) (d:=351) p134327747 p134328449 (by decide +kernel))
private theorem p134420651 : Nat.Prime 134420651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (31, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p31 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p134421017 : Nat.Prime 134421017 :=
  certified_prime (a:=5) (f:=[(2, 3), (23, 3), (1381, 1)]) (.cons p2 (.cons p23 (.cons p1381 .nil))) (by decide +kernel)
private theorem row2897 : Covered 2897 2898 :=
  one (certified_pair (j:=2897) (d:=183) p134420651 p134421017 (by decide +kernel))
private theorem p134513581 : Nat.Prime 134513581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1061, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1061 (.cons p2113 .nil))))) (by decide +kernel)
private theorem p134513623 : Nat.Prime 134513623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 10), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem row2898 : Covered 2898 2899 :=
  one (certified_pair (j:=2898) (d:=21) p134513581 p134513623 (by decide +kernel))
private theorem p137353 : Nat.Prime 137353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (59, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p97 .nil)))) (by decide +kernel)
private theorem p67302971 : Nat.Prime 67302971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (137353, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137353 .nil)))) (by decide +kernel)
private theorem p134605943 : Nat.Prime 134605943 :=
  certified_prime (a:=5) (f:=[(2, 1), (67302971, 1)]) (.cons p2 (.cons p67302971 .nil)) (by decide +kernel)
private theorem p3365171 : Nat.Prime 3365171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (487, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p487 (.cons p691 .nil)))) (by decide +kernel)
private theorem p6730343 : Nat.Prime 6730343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3365171, 1)]) (.cons p2 (.cons p3365171 .nil)) (by decide +kernel)
private theorem p134606861 : Nat.Prime 134606861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6730343, 1)]) (.cons p2 (.cons p5 (.cons p6730343 .nil))) (by decide +kernel)
private theorem row2899 : Covered 2899 2900 :=
  one (certified_pair (j:=2899) (d:=459) p134605943 p134606861 (by decide +kernel))
private theorem p306133 : Nat.Prime 306133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (97, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p263 .nil)))) (by decide +kernel)
private theorem p6734927 : Nat.Prime 6734927 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (306133, 1)]) (.cons p2 (.cons p11 (.cons p306133 .nil))) (by decide +kernel)
private theorem p134698541 : Nat.Prime 134698541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6734927, 1)]) (.cons p2 (.cons p5 (.cons p6734927 .nil))) (by decide +kernel)
private theorem p15497 : Nat.Prime 15497 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (149, 1)]) (.cons p2 (.cons p13 (.cons p149 .nil))) (by decide +kernel)
private theorem p67349963 : Nat.Prime 67349963 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (53, 1), (15497, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p15497 .nil)))) (by decide +kernel)
private theorem p134699927 : Nat.Prime 134699927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67349963, 1)]) (.cons p2 (.cons p67349963 .nil)) (by decide +kernel)
private theorem row2900 : Covered 2900 2901 :=
  one (certified_pair (j:=2900) (d:=693) p134698541 p134699927 (by decide +kernel))
private theorem p936053 : Nat.Prime 936053 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (47, 1), (383, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p383 .nil)))) (by decide +kernel)
private theorem p134791633 : Nat.Prime 134791633 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 2), (936053, 1)]) (.cons p2 (.cons p3 (.cons p936053 .nil))) (by decide +kernel)
private theorem p26153 : Nat.Prime 26153 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p467 .nil))) (by decide +kernel)
private theorem p134792563 : Nat.Prime 134792563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (859, 1), (26153, 1)]) (.cons p2 (.cons p3 (.cons p859 (.cons p26153 .nil)))) (by decide +kernel)
private theorem row2901 : Covered 2901 2902 :=
  one (certified_pair (j:=2901) (d:=465) p134791633 p134792563 (by decide +kernel))
private theorem p134884961 : Nat.Prime 134884961 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (83, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p1451 .nil))))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p4215157 : Nat.Prime 4215157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (2903, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2903 .nil)))) (by decide +kernel)
private theorem p67442513 : Nat.Prime 67442513 :=
  certified_prime (a:=3) (f:=[(2, 4), (4215157, 1)]) (.cons p2 (.cons p4215157 .nil)) (by decide +kernel)
private theorem p134885027 : Nat.Prime 134885027 :=
  certified_prime (a:=2) (f:=[(2, 1), (67442513, 1)]) (.cons p2 (.cons p67442513 .nil)) (by decide +kernel)
private theorem row2902 : Covered 2902 2903 :=
  one (certified_pair (j:=2902) (d:=33) p134884961 p134885027 (by decide +kernel))
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p134977361 : Nat.Prime 134977361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 3), (4919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4919 .nil)))) (by decide +kernel)
private theorem p1106381 : Nat.Prime 1106381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (47, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p107 .nil))))) (by decide +kernel)
private theorem p134978483 : Nat.Prime 134978483 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (1106381, 1)]) (.cons p2 (.cons p61 (.cons p1106381 .nil))) (by decide +kernel)
private theorem row2903 : Covered 2903 2904 :=
  one (certified_pair (j:=2903) (d:=561) p134977361 p134978483 (by decide +kernel))
private theorem p184523 : Nat.Prime 184523 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (47, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p151 .nil)))) (by decide +kernel)
private theorem p22511807 : Nat.Prime 22511807 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (184523, 1)]) (.cons p2 (.cons p61 (.cons p184523 .nil))) (by decide +kernel)
private theorem p135070843 : Nat.Prime 135070843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (22511807, 1)]) (.cons p2 (.cons p3 (.cons p22511807 .nil))) (by decide +kernel)
private theorem p135070921 : Nat.Prime 135070921 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (457, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 (.cons p821 .nil))))) (by decide +kernel)
private theorem row2904 : Covered 2904 2905 :=
  one (certified_pair (j:=2904) (d:=39) p135070843 p135070921 (by decide +kernel))
private theorem p21407 : Nat.Prime 21407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p135163799 : Nat.Prime 135163799 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (41, 1), (21407, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p21407 .nil))))) (by decide +kernel)
private theorem p1778473 : Nat.Prime 1778473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p135163949 : Nat.Prime 135163949 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1778473, 1)]) (.cons p2 (.cons p19 (.cons p1778473 .nil))) (by decide +kernel)
private theorem row2905 : Covered 2905 2906 :=
  one (certified_pair (j:=2905) (d:=75) p135163799 p135163949 (by decide +kernel))
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p135256757 : Nat.Prime 135256757 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (157, 1), (5821, 1)]) (.cons p2 (.cons p37 (.cons p157 (.cons p5821 .nil)))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p108553 : Nat.Prime 108553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4523, 1)]) (.cons p2 (.cons p3 (.cons p4523 .nil))) (by decide +kernel)
private theorem p135257039 : Nat.Prime 135257039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (89, 1), (108553, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p108553 .nil)))) (by decide +kernel)
private theorem row2906 : Covered 2906 2907 :=
  one (certified_pair (j:=2906) (d:=141) p135256757 p135257039 (by decide +kernel))
private theorem p135349639 : Nat.Prime 135349639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (197, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p197 (.cons p2663 .nil))))) (by decide +kernel)
private theorem p33569 : Nat.Prime 33569 :=
  certified_prime (a:=3) (f:=[(2, 5), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p2819797 : Nat.Prime 2819797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (33569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p33569 .nil)))) (by decide +kernel)
private theorem p11279189 : Nat.Prime 11279189 :=
  certified_prime (a:=2) (f:=[(2, 2), (2819797, 1)]) (.cons p2 (.cons p2819797 .nil)) (by decide +kernel)
private theorem p135350269 : Nat.Prime 135350269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11279189, 1)]) (.cons p2 (.cons p3 (.cons p11279189 .nil))) (by decide +kernel)
private theorem row2907 : Covered 2907 2908 :=
  one (certified_pair (j:=2907) (d:=315) p135349639 p135350269 (by decide +kernel))
private theorem p6772121 : Nat.Prime 6772121 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (23, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p433 .nil))))) (by decide +kernel)
private theorem p135442421 : Nat.Prime 135442421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6772121, 1)]) (.cons p2 (.cons p5 (.cons p6772121 .nil))) (by decide +kernel)
private theorem p67721831 : Nat.Prime 67721831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (47, 1), (13099, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p13099 .nil))))) (by decide +kernel)
private theorem p135443663 : Nat.Prime 135443663 :=
  certified_prime (a:=5) (f:=[(2, 1), (67721831, 1)]) (.cons p2 (.cons p67721831 .nil)) (by decide +kernel)
private theorem row2908 : Covered 2908 2909 :=
  one (certified_pair (j:=2908) (d:=621) p135442421 p135443663 (by decide +kernel))
private theorem p135535817 : Nat.Prime 135535817 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (113, 1), (607, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p113 (.cons p607 .nil))))) (by decide +kernel)
private theorem p372353 : Nat.Prime 372353 :=
  certified_prime (a:=3) (f:=[(2, 7), (2909, 1)]) (.cons p2 (.cons p2909 .nil)) (by decide +kernel)
private theorem p9681179 : Nat.Prime 9681179 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (372353, 1)]) (.cons p2 (.cons p13 (.cons p372353 .nil))) (by decide +kernel)
private theorem p135536507 : Nat.Prime 135536507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (9681179, 1)]) (.cons p2 (.cons p7 (.cons p9681179 .nil))) (by decide +kernel)
private theorem row2909 : Covered 2909 2910 :=
  one (certified_pair (j:=2909) (d:=345) p135535817 p135536507 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p1738837 : Nat.Prime 1738837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (4391, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4391 .nil)))) (by decide +kernel)
private theorem p135629287 : Nat.Prime 135629287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1738837, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1738837 .nil)))) (by decide +kernel)
private theorem p135629341 : Nat.Prime 135629341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p947 .nil))))))) (by decide +kernel)
private theorem row2910 : Covered 2910 2911 :=
  one (certified_pair (j:=2910) (d:=27) p135629287 p135629341 (by decide +kernel))
private theorem p135722459 : Nat.Prime 135722459 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1499, 1), (2663, 1)]) (.cons p2 (.cons p17 (.cons p1499 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p19889 : Nat.Prime 19889 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p135722537 : Nat.Prime 135722537 :=
  certified_prime (a:=3) (f:=[(2, 3), (853, 1), (19889, 1)]) (.cons p2 (.cons p853 (.cons p19889 .nil))) (by decide +kernel)
private theorem row2911 : Covered 2911 2912 :=
  one (certified_pair (j:=2911) (d:=39) p135722459 p135722537 (by decide +kernel))
private theorem p87623 : Nat.Prime 87623 :=
  certified_prime (a:=5) (f:=[(2, 1), (193, 1), (227, 1)]) (.cons p2 (.cons p193 (.cons p227 .nil))) (by decide +kernel)
private theorem p135815651 : Nat.Prime 135815651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (31, 1), (87623, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p87623 .nil)))) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p135815777 : Nat.Prime 135815777 :=
  certified_prime (a:=3) (f:=[(2, 5), (571, 1), (7433, 1)]) (.cons p2 (.cons p571 (.cons p7433 .nil))) (by decide +kernel)
private theorem row2912 : Covered 2912 2913 :=
  one (certified_pair (j:=2912) (d:=63) p135815651 p135815777 (by decide +kernel))
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p135908947 : Nat.Prime 135908947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1193, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p1193 (.cons p6329 .nil)))) (by decide +kernel)
private theorem p135908977 : Nat.Prime 135908977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (61, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p61 (.cons p349 .nil)))))) (by decide +kernel)
private theorem row2913 : Covered 2913 2914 :=
  one (certified_pair (j:=2913) (d:=15) p135908947 p135908977 (by decide +kernel))
private theorem p931517 : Nat.Prime 931517 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (1301, 1)]) (.cons p2 (.cons p179 (.cons p1301 .nil))) (by decide +kernel)
private theorem p136001483 : Nat.Prime 136001483 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (931517, 1)]) (.cons p2 (.cons p73 (.cons p931517 .nil))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p19429 : Nat.Prime 19429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p1619 .nil))) (by decide +kernel)
private theorem p136003001 : Nat.Prime 136003001 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 3), (7, 1), (19429, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19429 .nil)))) (by decide +kernel)
private theorem row2914 : Covered 2914 2915 :=
  one (certified_pair (j:=2914) (d:=759) p136001483 p136003001 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p136095437 : Nat.Prime 136095437 :=
  certified_prime (a:=2) (f:=[(2, 2), (2153, 1), (15803, 1)]) (.cons p2 (.cons p2153 (.cons p15803 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p136095671 : Nat.Prime 136095671 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (19, 1), (79, 1), (9067, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p79 (.cons p9067 .nil))))) (by decide +kernel)
private theorem row2915 : Covered 2915 2916 :=
  one (certified_pair (j:=2915) (d:=117) p136095437 p136095671 (by decide +kernel))
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p136188889 : Nat.Prime 136188889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 2), (23, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p136188907 : Nat.Prime 136188907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (193, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p193 (.cons p317 .nil)))))) (by decide +kernel)
private theorem row2916 : Covered 2916 2917 :=
  one (certified_pair (j:=2916) (d:=9) p136188889 p136188907 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p68141 : Nat.Prime 68141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (3407, 1)]) (.cons p2 (.cons p5 (.cons p3407 .nil))) (by decide +kernel)
private theorem p136282001 : Nat.Prime 136282001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (68141, 1)]) (.cons p2 (.cons p5 (.cons p68141 .nil))) (by decide +kernel)
private theorem p91711 : Nat.Prime 91711 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p136282547 : Nat.Prime 136282547 :=
  certified_prime (a:=2) (f:=[(2, 1), (743, 1), (91711, 1)]) (.cons p2 (.cons p743 (.cons p91711 .nil))) (by decide +kernel)
private theorem row2917 : Covered 2917 2918 :=
  one (certified_pair (j:=2917) (d:=273) p136282001 p136282547 (by decide +kernel))
private theorem p573007 : Nat.Prime 573007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (1949, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1949 .nil)))) (by decide +kernel)
private theorem p136375667 : Nat.Prime 136375667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (573007, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p573007 .nil)))) (by decide +kernel)
private theorem p274951 : Nat.Prime 274951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 .nil))))) (by decide +kernel)
private theorem p136375697 : Nat.Prime 136375697 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (274951, 1)]) (.cons p2 (.cons p31 (.cons p274951 .nil))) (by decide +kernel)
private theorem row2918 : Covered 2918 2919 :=
  one (certified_pair (j:=2918) (d:=15) p136375667 p136375697 (by decide +kernel))
private theorem p14341 : Nat.Prime 14341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 .nil)))) (by decide +kernel)
private theorem p136468957 : Nat.Prime 136468957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (61, 1), (14341, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p14341 .nil))))) (by decide +kernel)
private theorem p14779 : Nat.Prime 14779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (821, 1)]) (.cons p2 (.cons p3 (.cons p821 .nil))) (by decide +kernel)
private theorem p136469287 : Nat.Prime 136469287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (19, 1), (14779, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p14779 .nil)))) (by decide +kernel)
private theorem row2919 : Covered 2919 2920 :=
  one (certified_pair (j:=2919) (d:=165) p136468957 p136469287 (by decide +kernel))
private theorem p136562351 : Nat.Prime 136562351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (431, 1), (6337, 1)]) (.cons p2 (.cons p5 (.cons p431 (.cons p6337 .nil)))) (by decide +kernel)
private theorem p2008277 : Nat.Prime 2008277 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (9473, 1)]) (.cons p2 (.cons p53 (.cons p9473 .nil))) (by decide +kernel)
private theorem p136562837 : Nat.Prime 136562837 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (2008277, 1)]) (.cons p2 (.cons p17 (.cons p2008277 .nil))) (by decide +kernel)
private theorem row2920 : Covered 2920 2921 :=
  one (certified_pair (j:=2920) (d:=243) p136562351 p136562837 (by decide +kernel))
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p9761123 : Nat.Prime 9761123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (9551, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p9551 .nil)))) (by decide +kernel)
private theorem p136655723 : Nat.Prime 136655723 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (9761123, 1)]) (.cons p2 (.cons p7 (.cons p9761123 .nil))) (by decide +kernel)
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p18959 : Nat.Prime 18959 :=
  certified_prime (a:=13) (f:=[(2, 1), (9479, 1)]) (.cons p2 (.cons p9479 .nil)) (by decide +kernel)
private theorem p136656473 : Nat.Prime 136656473 :=
  certified_prime (a:=5) (f:=[(2, 3), (17, 1), (53, 1), (18959, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p18959 .nil)))) (by decide +kernel)
private theorem row2921 : Covered 2921 2922 :=
  one (certified_pair (j:=2921) (d:=375) p136655723 p136656473 (by decide +kernel))
private theorem p949649 : Nat.Prime 949649 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p139 .nil)))) (by decide +kernel)
private theorem p11395789 : Nat.Prime 11395789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (949649, 1)]) (.cons p2 (.cons p3 (.cons p949649 .nil))) (by decide +kernel)
private theorem p136749469 : Nat.Prime 136749469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11395789, 1)]) (.cons p2 (.cons p3 (.cons p11395789 .nil))) (by decide +kernel)
private theorem p20533 : Nat.Prime 20533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7597211 : Nat.Prime 7597211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (20533, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p20533 .nil)))) (by decide +kernel)
private theorem p136749799 : Nat.Prime 136749799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7597211, 1)]) (.cons p2 (.cons p3 (.cons p7597211 .nil))) (by decide +kernel)
private theorem row2922 : Covered 2922 2923 :=
  one (certified_pair (j:=2922) (d:=165) p136749469 p136749799 (by decide +kernel))
private theorem p42131 : Nat.Prime 42131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p383 .nil)))) (by decide +kernel)
private theorem p84263 : Nat.Prime 84263 :=
  certified_prime (a:=5) (f:=[(2, 1), (42131, 1)]) (.cons p2 (.cons p42131 .nil)) (by decide +kernel)
private theorem p9774509 : Nat.Prime 9774509 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (84263, 1)]) (.cons p2 (.cons p29 (.cons p84263 .nil))) (by decide +kernel)
private theorem p136843127 : Nat.Prime 136843127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (9774509, 1)]) (.cons p2 (.cons p7 (.cons p9774509 .nil))) (by decide +kernel)
private theorem p246121 : Nat.Prime 246121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p293 .nil))))) (by decide +kernel)
private theorem p136843277 : Nat.Prime 136843277 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (246121, 1)]) (.cons p2 (.cons p139 (.cons p246121 .nil))) (by decide +kernel)
private theorem row2923 : Covered 2923 2924 :=
  one (certified_pair (j:=2923) (d:=75) p136843127 p136843277 (by decide +kernel))
private theorem p136936757 : Nat.Prime 136936757 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (47, 1), (2879, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p47 (.cons p2879 .nil))))) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p68468423 : Nat.Prime 68468423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1), (5077, 1)]) (.cons p2 (.cons p11 (.cons p613 (.cons p5077 .nil)))) (by decide +kernel)
private theorem p136936847 : Nat.Prime 136936847 :=
  certified_prime (a:=5) (f:=[(2, 1), (68468423, 1)]) (.cons p2 (.cons p68468423 .nil)) (by decide +kernel)
private theorem row2924 : Covered 2924 2925 :=
  one (certified_pair (j:=2924) (d:=45) p136936757 p136936847 (by decide +kernel))
private theorem p137030167 : Nat.Prime 137030167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (13, 1), (17, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p19 (.cons p37 .nil))))))) (by decide +kernel)
private theorem p456769 : Nat.Prime 456769 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p137030701 : Nat.Prime 137030701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (456769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p456769 .nil)))) (by decide +kernel)
private theorem row2925 : Covered 2925 2926 :=
  one (certified_pair (j:=2925) (d:=267) p137030167 p137030701 (by decide +kernel))
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p19259 : Nat.Prime 19259 :=
  certified_prime (a:=2) (f:=[(2, 1), (9629, 1)]) (.cons p2 (.cons p9629 .nil)) (by decide +kernel)
private theorem p17140511 : Nat.Prime 17140511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (89, 1), (19259, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p19259 .nil)))) (by decide +kernel)
private theorem p137124089 : Nat.Prime 137124089 :=
  certified_prime (a:=3) (f:=[(2, 3), (17140511, 1)]) (.cons p2 (.cons p17140511 .nil)) (by decide +kernel)
private theorem p23773 : Nat.Prime 23773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p95093 : Nat.Prime 95093 :=
  certified_prime (a:=2) (f:=[(2, 2), (23773, 1)]) (.cons p2 (.cons p23773 .nil)) (by decide +kernel)
private theorem p137124107 : Nat.Prime 137124107 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (103, 1), (95093, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p95093 .nil)))) (by decide +kernel)
private theorem row2926 : Covered 2926 2927 :=
  one (certified_pair (j:=2926) (d:=9) p137124089 p137124107 (by decide +kernel))
private theorem p137217599 : Nat.Prime 137217599 :=
  certified_prime (a:=21) (f:=[(2, 1), (7, 1), (59, 1), (271, 1), (613, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p271 (.cons p613 .nil))))) (by decide +kernel)
private theorem p18553 : Nat.Prime 18553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p137217989 : Nat.Prime 137217989 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 2), (18553, 1)]) (.cons p2 (.cons p43 (.cons p18553 .nil))) (by decide +kernel)
private theorem row2927 : Covered 2927 2928 :=
  one (certified_pair (j:=2927) (d:=195) p137217599 p137217989 (by decide +kernel))
private theorem p33409 : Nat.Prime 33409 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p137310991 : Nat.Prime 137310991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (137, 1), (33409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p33409 .nil))))) (by decide +kernel)
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p137312053 : Nat.Prime 137312053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1), (12007, 1)]) (.cons p2 (.cons p3 (.cons p953 (.cons p12007 .nil)))) (by decide +kernel)
private theorem row2928 : Covered 2928 2929 :=
  one (certified_pair (j:=2928) (d:=531) p137310991 p137312053 (by decide +kernel))
private theorem p173491 : Nat.Prime 173491 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (5783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5783 .nil)))) (by decide +kernel)
private theorem p1040947 : Nat.Prime 1040947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173491, 1)]) (.cons p2 (.cons p3 (.cons p173491 .nil))) (by decide +kernel)
private theorem p6245683 : Nat.Prime 6245683 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (1040947, 1)]) (.cons p2 (.cons p3 (.cons p1040947 .nil))) (by decide +kernel)
private theorem p137405027 : Nat.Prime 137405027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (6245683, 1)]) (.cons p2 (.cons p11 (.cons p6245683 .nil))) (by decide +kernel)
private theorem p25867 : Nat.Prime 25867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p4293923 : Nat.Prime 4293923 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (25867, 1)]) (.cons p2 (.cons p83 (.cons p25867 .nil))) (by decide +kernel)
private theorem p137405537 : Nat.Prime 137405537 :=
  certified_prime (a:=3) (f:=[(2, 5), (4293923, 1)]) (.cons p2 (.cons p4293923 .nil)) (by decide +kernel)
private theorem row2929 : Covered 2929 2930 :=
  one (certified_pair (j:=2929) (d:=255) p137405027 p137405537 (by decide +kernel))
private theorem p102611 : Nat.Prime 102611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p331 .nil)))) (by decide +kernel)
private theorem p137498741 : Nat.Prime 137498741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (67, 1), (102611, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p102611 .nil)))) (by decide +kernel)
private theorem p6249973 : Nat.Prime 6249973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (53, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p317 .nil))))) (by decide +kernel)
private theorem p137499407 : Nat.Prime 137499407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6249973, 1)]) (.cons p2 (.cons p11 (.cons p6249973 .nil))) (by decide +kernel)
private theorem row2930 : Covered 2930 2931 :=
  one (certified_pair (j:=2930) (d:=333) p137498741 p137499407 (by decide +kernel))
private theorem p22932121 : Nat.Prime 22932121 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p59 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p137592727 : Nat.Prime 137592727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (22932121, 1)]) (.cons p2 (.cons p3 (.cons p22932121 .nil))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p11466089 : Nat.Prime 11466089 :=
  certified_prime (a:=3) (f:=[(2, 3), (337, 1), (4253, 1)]) (.cons p2 (.cons p337 (.cons p4253 .nil))) (by decide +kernel)
private theorem p137593069 : Nat.Prime 137593069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11466089, 1)]) (.cons p2 (.cons p3 (.cons p11466089 .nil))) (by decide +kernel)
private theorem row2931 : Covered 2931 2932 :=
  one (certified_pair (j:=2931) (d:=171) p137592727 p137593069 (by decide +kernel))
private theorem p137686709 : Nat.Prime 137686709 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (229, 1), (1811, 1)]) (.cons p2 (.cons p83 (.cons p229 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p20849 : Nat.Prime 20849 :=
  certified_prime (a:=3) (f:=[(2, 4), (1303, 1)]) (.cons p2 (.cons p1303 .nil)) (by decide +kernel)
private theorem p68843399 : Nat.Prime 68843399 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (127, 1), (20849, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p20849 .nil)))) (by decide +kernel)
private theorem p137686799 : Nat.Prime 137686799 :=
  certified_prime (a:=23) (f:=[(2, 1), (68843399, 1)]) (.cons p2 (.cons p68843399 .nil)) (by decide +kernel)
private theorem row2932 : Covered 2932 2933 :=
  one (certified_pair (j:=2932) (d:=45) p137686709 p137686799 (by decide +kernel))
private theorem p137780441 : Nat.Prime 137780441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (263, 1), (1871, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p195157 : Nat.Prime 195157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 .nil)))) (by decide +kernel)
private theorem p137780843 : Nat.Prime 137780843 :=
  certified_prime (a:=2) (f:=[(2, 1), (353, 1), (195157, 1)]) (.cons p2 (.cons p353 (.cons p195157 .nil))) (by decide +kernel)
private theorem row2933 : Covered 2933 2934 :=
  one (certified_pair (j:=2933) (d:=201) p137780441 p137780843 (by decide +kernel))
private theorem p547121 : Nat.Prime 547121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (977, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p977 .nil)))) (by decide +kernel)
private theorem p137874493 : Nat.Prime 137874493 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (7, 1), (547121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p547121 .nil)))) (by decide +kernel)
private theorem p76597 : Nat.Prime 76597 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (13, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p491 .nil)))) (by decide +kernel)
private theorem p4595821 : Nat.Prime 4595821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (76597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p76597 .nil)))) (by decide +kernel)
private theorem p137874631 : Nat.Prime 137874631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4595821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4595821 .nil)))) (by decide +kernel)
private theorem row2934 : Covered 2934 2935 :=
  one (certified_pair (j:=2934) (d:=69) p137874493 p137874631 (by decide +kernel))
private theorem p59011 : Nat.Prime 59011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p281 .nil))))) (by decide +kernel)
private theorem p137967719 : Nat.Prime 137967719 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (167, 1), (59011, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p59011 .nil)))) (by decide +kernel)
private theorem p355591 : Nat.Prime 355591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 .nil)))) (by decide +kernel)
private theorem p137969309 : Nat.Prime 137969309 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (355591, 1)]) (.cons p2 (.cons p97 (.cons p355591 .nil))) (by decide +kernel)
private theorem row2935 : Covered 2935 2936 :=
  one (certified_pair (j:=2935) (d:=795) p137967719 p137969309 (by decide +kernel))
private theorem p138061529 : Nat.Prime 138061529 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (457, 1), (3433, 1)]) (.cons p2 (.cons p11 (.cons p457 (.cons p3433 .nil)))) (by decide +kernel)
private theorem p67021 : Nat.Prime 67021 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p670211 : Nat.Prime 670211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (67021, 1)]) (.cons p2 (.cons p5 (.cons p67021 .nil))) (by decide +kernel)
private theorem p138063467 : Nat.Prime 138063467 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (670211, 1)]) (.cons p2 (.cons p103 (.cons p670211 .nil))) (by decide +kernel)
private theorem row2936 : Covered 2936 2937 :=
  one (certified_pair (j:=2936) (d:=969) p138061529 p138063467 (by decide +kernel))
private theorem p23026063 : Nat.Prime 23026063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (37, 1), (53, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p53 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p138156379 : Nat.Prime 138156379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23026063, 1)]) (.cons p2 (.cons p3 (.cons p23026063 .nil))) (by decide +kernel)
private theorem p822361 : Nat.Prime 822361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p138156649 : Nat.Prime 138156649 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (822361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p822361 .nil)))) (by decide +kernel)
private theorem row2937 : Covered 2937 2938 :=
  one (certified_pair (j:=2937) (d:=135) p138156379 p138156649 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p13759 : Nat.Prime 13759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p2293 .nil))) (by decide +kernel)
private theorem p138250433 : Nat.Prime 138250433 :=
  certified_prime (a:=3) (f:=[(2, 6), (157, 1), (13759, 1)]) (.cons p2 (.cons p157 (.cons p13759 .nil))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p13825069 : Nat.Prime 13825069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (467, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p2467 .nil)))) (by decide +kernel)
private theorem p138250691 : Nat.Prime 138250691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13825069, 1)]) (.cons p2 (.cons p5 (.cons p13825069 .nil))) (by decide +kernel)
private theorem row2938 : Covered 2938 2939 :=
  one (certified_pair (j:=2938) (d:=129) p138250433 p138250691 (by decide +kernel))
private theorem p22769 : Nat.Prime 22769 :=
  certified_prime (a:=3) (f:=[(2, 4), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p1411679 : Nat.Prime 1411679 :=
  certified_prime (a:=11) (f:=[(2, 1), (31, 1), (22769, 1)]) (.cons p2 (.cons p31 (.cons p22769 .nil))) (by decide +kernel)
private theorem p138344543 : Nat.Prime 138344543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (1411679, 1)]) (.cons p2 (.cons p7 (.cons p1411679 .nil))) (by decide +kernel)
private theorem p138344741 : Nat.Prime 138344741 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (223, 1), (31019, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p31019 .nil)))) (by decide +kernel)
private theorem row2939 : Covered 2939 2940 :=
  one (certified_pair (j:=2939) (d:=99) p138344543 p138344741 (by decide +kernel))
private theorem p303593 : Nat.Prime 303593 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1), (277, 1)]) (.cons p2 (.cons p137 (.cons p277 .nil))) (by decide +kernel)
private theorem p138438409 : Nat.Prime 138438409 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (303593, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p303593 .nil)))) (by decide +kernel)
private theorem p138439099 : Nat.Prime 138439099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (29, 1), (73, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p73 (.cons p173 .nil)))))) (by decide +kernel)
private theorem row2940 : Covered 2940 2941 :=
  one (certified_pair (j:=2940) (d:=345) p138438409 p138439099 (by decide +kernel))
private theorem p8627 : Nat.Prime 8627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p19 (.cons p227 .nil))) (by decide +kernel)
private theorem p138532367 : Nat.Prime 138532367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (37, 1), (8627, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p37 (.cons p8627 .nil))))) (by decide +kernel)
private theorem p143113 : Nat.Prime 143113 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3148487 : Nat.Prime 3148487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (143113, 1)]) (.cons p2 (.cons p11 (.cons p143113 .nil))) (by decide +kernel)
private theorem p138533429 : Nat.Prime 138533429 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (3148487, 1)]) (.cons p2 (.cons p11 (.cons p3148487 .nil))) (by decide +kernel)
private theorem row2941 : Covered 2941 2942 :=
  one (certified_pair (j:=2941) (d:=531) p138532367 p138533429 (by decide +kernel))
private theorem p2772533 : Nat.Prime 2772533 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (83, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p138626651 : Nat.Prime 138626651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (2772533, 1)]) (.cons p2 (.cons p5 (.cons p2772533 .nil))) (by decide +kernel)
private theorem p138627497 : Nat.Prime 138627497 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (19, 1), (113, 1), (1153, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p113 (.cons p1153 .nil))))) (by decide +kernel)
private theorem row2942 : Covered 2942 2943 :=
  one (certified_pair (j:=2942) (d:=423) p138626651 p138627497 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p138720853 : Nat.Prime 138720853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1321, 1), (2917, 1)]) (.cons p2 (.cons p3 (.cons p1321 (.cons p2917 .nil)))) (by decide +kernel)
private theorem p64223 : Nat.Prime 64223 :=
  certified_prime (a:=5) (f:=[(2, 1), (163, 1), (197, 1)]) (.cons p2 (.cons p163 (.cons p197 .nil))) (by decide +kernel)
private theorem p4624057 : Nat.Prime 4624057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (64223, 1)]) (.cons p2 (.cons p3 (.cons p64223 .nil))) (by decide +kernel)
private theorem p138721711 : Nat.Prime 138721711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4624057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4624057 .nil)))) (by decide +kernel)
private theorem row2943 : Covered 2943 2944 :=
  one (certified_pair (j:=2943) (d:=429) p138720853 p138721711 (by decide +kernel))
private theorem p1577449 : Nat.Prime 1577449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (67, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p109 .nil)))) (by decide +kernel)
private theorem p138815513 : Nat.Prime 138815513 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1577449, 1)]) (.cons p2 (.cons p11 (.cons p1577449 .nil))) (by decide +kernel)
private theorem p40471 : Nat.Prime 40471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p138815531 : Nat.Prime 138815531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 3), (40471, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p40471 .nil)))) (by decide +kernel)
private theorem row2944 : Covered 2944 2945 :=
  one (certified_pair (j:=2944) (d:=9) p138815513 p138815531 (by decide +kernel))
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p284651 : Nat.Prime 284651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (5693, 1)]) (.cons p2 (.cons p5 (.cons p5693 .nil))) (by decide +kernel)
private theorem p138909689 : Nat.Prime 138909689 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (284651, 1)]) (.cons p2 (.cons p61 (.cons p284651 .nil))) (by decide +kernel)
private theorem p383729 : Nat.Prime 383729 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (827, 1)]) (.cons p2 (.cons p29 (.cons p827 .nil))) (by decide +kernel)
private theorem p138909899 : Nat.Prime 138909899 :=
  certified_prime (a:=2) (f:=[(2, 1), (181, 1), (383729, 1)]) (.cons p2 (.cons p181 (.cons p383729 .nil))) (by decide +kernel)
private theorem row2945 : Covered 2945 2946 :=
  one (certified_pair (j:=2945) (d:=105) p138909689 p138909899 (by decide +kernel))
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p139004077 : Nat.Prime 139004077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (29, 1), (21023, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p21023 .nil))))) (by decide +kernel)
private theorem p139004119 : Nat.Prime 139004119 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (59, 1), (73, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p73 (.cons p163 .nil)))))) (by decide +kernel)
private theorem row2946 : Covered 2946 2947 :=
  one (certified_pair (j:=2946) (d:=21) p139004077 p139004119 (by decide +kernel))
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p15149 : Nat.Prime 15149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p541 .nil))) (by decide +kernel)
private theorem p139098119 : Nat.Prime 139098119 :=
  certified_prime (a:=17) (f:=[(2, 1), (4591, 1), (15149, 1)]) (.cons p2 (.cons p4591 (.cons p15149 .nil))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p965963 : Nat.Prime 965963 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (3803, 1)]) (.cons p2 (.cons p127 (.cons p3803 .nil))) (by decide +kernel)
private theorem p1931927 : Nat.Prime 1931927 :=
  certified_prime (a:=5) (f:=[(2, 1), (965963, 1)]) (.cons p2 (.cons p965963 .nil)) (by decide +kernel)
private theorem p34774687 : Nat.Prime 34774687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1931927, 1)]) (.cons p2 (.cons p3 (.cons p1931927 .nil))) (by decide +kernel)
private theorem p139098749 : Nat.Prime 139098749 :=
  certified_prime (a:=2) (f:=[(2, 2), (34774687, 1)]) (.cons p2 (.cons p34774687 .nil)) (by decide +kernel)
private theorem row2947 : Covered 2947 2948 :=
  one (certified_pair (j:=2947) (d:=315) p139098119 p139098749 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p139192553 : Nat.Prime 139192553 :=
  certified_prime (a:=3) (f:=[(2, 3), (103, 1), (251, 1), (673, 1)]) (.cons p2 (.cons p103 (.cons p251 (.cons p673 .nil)))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p36629 : Nat.Prime 36629 :=
  certified_prime (a:=2) (f:=[(2, 2), (9157, 1)]) (.cons p2 (.cons p9157 .nil)) (by decide +kernel)
private theorem p73259 : Nat.Prime 73259 :=
  certified_prime (a:=2) (f:=[(2, 1), (36629, 1)]) (.cons p2 (.cons p36629 .nil)) (by decide +kernel)
private theorem p146519 : Nat.Prime 146519 :=
  certified_prime (a:=7) (f:=[(2, 1), (73259, 1)]) (.cons p2 (.cons p73259 .nil)) (by decide +kernel)
private theorem p139193051 : Nat.Prime 139193051 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (146519, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p146519 .nil)))) (by decide +kernel)
private theorem row2948 : Covered 2948 2949 :=
  one (certified_pair (j:=2948) (d:=249) p139192553 p139193051 (by decide +kernel))
private theorem p10067 : Nat.Prime 10067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p139287013 : Nat.Prime 139287013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1153, 1), (10067, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p10067 .nil)))) (by decide +kernel)
private theorem p422083 : Nat.Prime 422083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (131, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p179 .nil)))) (by decide +kernel)
private theorem p139287391 : Nat.Prime 139287391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (422083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p422083 .nil))))) (by decide +kernel)
private theorem row2949 : Covered 2949 2950 :=
  one (certified_pair (j:=2949) (d:=189) p139287013 p139287391 (by decide +kernel))
private theorem p63761 : Nat.Prime 63761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p797 .nil))) (by decide +kernel)
private theorem p139381547 : Nat.Prime 139381547 :=
  certified_prime (a:=2) (f:=[(2, 1), (1093, 1), (63761, 1)]) (.cons p2 (.cons p1093 (.cons p63761 .nil))) (by decide +kernel)
private theorem p183397 : Nat.Prime 183397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p31 .nil))))) (by decide +kernel)
private theorem p139381721 : Nat.Prime 139381721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (183397, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p183397 .nil)))) (by decide +kernel)
private theorem row2950 : Covered 2950 2951 :=
  one (certified_pair (j:=2950) (d:=87) p139381547 p139381721 (by decide +kernel))
private theorem p139475213 : Nat.Prime 139475213 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (263, 1), (673, 1)]) (.cons p2 (.cons p197 (.cons p263 (.cons p673 .nil)))) (by decide +kernel)
private theorem p9293 : Nat.Prime 9293 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (101, 1)]) (.cons p2 (.cons p23 (.cons p101 .nil))) (by decide +kernel)
private theorem p18587 : Nat.Prime 18587 :=
  certified_prime (a:=2) (f:=[(2, 1), (9293, 1)]) (.cons p2 (.cons p9293 .nil)) (by decide +kernel)
private theorem p1040873 : Nat.Prime 1040873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (18587, 1)]) (.cons p2 (.cons p7 (.cons p18587 .nil))) (by decide +kernel)
private theorem p139476983 : Nat.Prime 139476983 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (1040873, 1)]) (.cons p2 (.cons p67 (.cons p1040873 .nil))) (by decide +kernel)
private theorem row2951 : Covered 2951 2952 :=
  one (certified_pair (j:=2951) (d:=885) p139475213 p139476983 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p48869 : Nat.Prime 48869 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (643, 1)]) (.cons p2 (.cons p19 (.cons p643 .nil))) (by decide +kernel)
private theorem p3323093 : Nat.Prime 3323093 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (48869, 1)]) (.cons p2 (.cons p17 (.cons p48869 .nil))) (by decide +kernel)
private theorem p139569907 : Nat.Prime 139569907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (3323093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3323093 .nil)))) (by decide +kernel)
private theorem p139571281 : Nat.Prime 139571281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (149, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p1301 .nil))))) (by decide +kernel)
private theorem row2952 : Covered 2952 2953 :=
  one (certified_pair (j:=2952) (d:=687) p139569907 p139571281 (by decide +kernel))
private theorem p139664477 : Nat.Prime 139664477 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (73, 1), (68329, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p68329 .nil)))) (by decide +kernel)
private theorem p13171 : Nat.Prime 13171 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p439 .nil)))) (by decide +kernel)
private theorem p289763 : Nat.Prime 289763 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13171, 1)]) (.cons p2 (.cons p11 (.cons p13171 .nil))) (by decide +kernel)
private theorem p139665767 : Nat.Prime 139665767 :=
  certified_prime (a:=5) (f:=[(2, 1), (241, 1), (289763, 1)]) (.cons p2 (.cons p241 (.cons p289763 .nil))) (by decide +kernel)
private theorem row2953 : Covered 2953 2954 :=
  one (certified_pair (j:=2953) (d:=645) p139664477 p139665767 (by decide +kernel))
private theorem p499141 : Nat.Prime 499141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p59 .nil))))) (by decide +kernel)
private theorem p139759481 : Nat.Prime 139759481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (499141, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p499141 .nil)))) (by decide +kernel)
private theorem p140321 : Nat.Prime 140321 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p877 .nil))) (by decide +kernel)
private theorem p841927 : Nat.Prime 841927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (140321, 1)]) (.cons p2 (.cons p3 (.cons p140321 .nil))) (by decide +kernel)
private theorem p139759883 : Nat.Prime 139759883 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (841927, 1)]) (.cons p2 (.cons p83 (.cons p841927 .nil))) (by decide +kernel)
private theorem row2954 : Covered 2954 2955 :=
  one (certified_pair (j:=2954) (d:=201) p139759481 p139759883 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p1371119 : Nat.Prime 1371119 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 2), (17, 1), (823, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p823 .nil)))) (by decide +kernel)
private theorem p139854139 : Nat.Prime 139854139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1371119, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1371119 .nil)))) (by decide +kernel)
private theorem p5827267 : Nat.Prime 5827267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (523, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p619 .nil)))) (by decide +kernel)
private theorem p139854409 : Nat.Prime 139854409 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5827267, 1)]) (.cons p2 (.cons p3 (.cons p5827267 .nil))) (by decide +kernel)
private theorem row2955 : Covered 2955 2956 :=
  one (certified_pair (j:=2955) (d:=135) p139854139 p139854409 (by decide +kernel))
private theorem p20177 : Nat.Prime 20177 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (97, 1)]) (.cons p2 (.cons p13 (.cons p97 .nil))) (by decide +kernel)
private theorem p121063 : Nat.Prime 121063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (20177, 1)]) (.cons p2 (.cons p3 (.cons p20177 .nil))) (by decide +kernel)
private theorem p139948829 : Nat.Prime 139948829 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (121063, 1)]) (.cons p2 (.cons p17 (.cons p121063 .nil))) (by decide +kernel)
private theorem p182701 : Nat.Prime 182701 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p139948967 : Nat.Prime 139948967 :=
  certified_prime (a:=5) (f:=[(2, 1), (383, 1), (182701, 1)]) (.cons p2 (.cons p383 (.cons p182701 .nil))) (by decide +kernel)
private theorem row2956 : Covered 2956 2957 :=
  one (certified_pair (j:=2956) (d:=69) p139948829 p139948967 (by decide +kernel))
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p140043401 : Nat.Prime 140043401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (67, 1), (1493, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p578693 : Nat.Prime 578693 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (727, 1)]) (.cons p2 (.cons p199 (.cons p727 .nil))) (by decide +kernel)
private theorem p140043707 : Nat.Prime 140043707 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (578693, 1)]) (.cons p2 (.cons p11 (.cons p578693 .nil))) (by decide +kernel)
private theorem row2957 : Covered 2957 2958 :=
  one (certified_pair (j:=2957) (d:=153) p140043401 p140043707 (by decide +kernel))
private theorem p140137687 : Nat.Prime 140137687 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (13, 1), (29, 1), (107, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p107 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p1668319 : Nat.Prime 1668319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p140138797 : Nat.Prime 140138797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1668319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1668319 .nil)))) (by decide +kernel)
private theorem row2958 : Covered 2958 2959 :=
  one (certified_pair (j:=2958) (d:=555) p140137687 p140138797 (by decide +kernel))
private theorem p187477 : Nat.Prime 187477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p919 .nil)))) (by decide +kernel)
private theorem p140232797 : Nat.Prime 140232797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (187477, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p187477 .nil)))) (by decide +kernel)
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p140233127 : Nat.Prime 140233127 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (587, 1), (10859, 1)]) (.cons p2 (.cons p11 (.cons p587 (.cons p10859 .nil)))) (by decide +kernel)
private theorem row2959 : Covered 2959 2960 :=
  one (certified_pair (j:=2959) (d:=165) p140232797 p140233127 (by decide +kernel))
private theorem p140327657 : Nat.Prime 140327657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (223, 1), (661, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p223 (.cons p661 .nil))))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p1275707 : Nat.Prime 1275707 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (3023, 1)]) (.cons p2 (.cons p211 (.cons p3023 .nil))) (by decide +kernel)
private theorem p140327771 : Nat.Prime 140327771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (1275707, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1275707 .nil)))) (by decide +kernel)
private theorem row2960 : Covered 2960 2961 :=
  one (certified_pair (j:=2960) (d:=57) p140327657 p140327771 (by decide +kernel))
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p95917 : Nat.Prime 95917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7993, 1)]) (.cons p2 (.cons p3 (.cons p7993 .nil))) (by decide +kernel)
private theorem p140422489 : Nat.Prime 140422489 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (61, 1), (95917, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p95917 .nil)))) (by decide +kernel)
private theorem p13873 : Nat.Prime 13873 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p140422507 : Nat.Prime 140422507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (241, 1), (13873, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p13873 .nil))))) (by decide +kernel)
private theorem row2961 : Covered 2961 2962 :=
  one (certified_pair (j:=2961) (d:=9) p140422489 p140422507 (by decide +kernel))
private theorem p772073 : Nat.Prime 772073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (811, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p811 .nil)))) (by decide +kernel)
private theorem p140517287 : Nat.Prime 140517287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (772073, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p772073 .nil)))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p84649 : Nat.Prime 84649 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p3527 .nil))) (by decide +kernel)
private theorem p140517341 : Nat.Prime 140517341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (84649, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p84649 .nil)))) (by decide +kernel)
private theorem row2962 : Covered 2962 2963 :=
  one (certified_pair (j:=2962) (d:=27) p140517287 p140517341 (by decide +kernel))
private theorem p532621 : Nat.Prime 532621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p269 .nil))))) (by decide +kernel)
private theorem p6391453 : Nat.Prime 6391453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (532621, 1)]) (.cons p2 (.cons p3 (.cons p532621 .nil))) (by decide +kernel)
private theorem p140611967 : Nat.Prime 140611967 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6391453, 1)]) (.cons p2 (.cons p11 (.cons p6391453 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p11443 : Nat.Prime 11443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p183089 : Nat.Prime 183089 :=
  certified_prime (a:=3) (f:=[(2, 4), (11443, 1)]) (.cons p2 (.cons p11443 .nil)) (by decide +kernel)
private theorem p35153089 : Nat.Prime 35153089 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (183089, 1)]) (.cons p2 (.cons p3 (.cons p183089 .nil))) (by decide +kernel)
private theorem p140612357 : Nat.Prime 140612357 :=
  certified_prime (a:=2) (f:=[(2, 2), (35153089, 1)]) (.cons p2 (.cons p35153089 .nil)) (by decide +kernel)
private theorem row2963 : Covered 2963 2964 :=
  one (certified_pair (j:=2963) (d:=195) p140611967 p140612357 (by decide +kernel))
private theorem p868561 : Nat.Prime 868561 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p140706883 : Nat.Prime 140706883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (868561, 1)]) (.cons p2 (.cons p3 (.cons p868561 .nil))) (by decide +kernel)
private theorem p14657 : Nat.Prime 14657 :=
  certified_prime (a:=3) (f:=[(2, 6), (229, 1)]) (.cons p2 (.cons p229 .nil)) (by decide +kernel)
private theorem p140707201 : Nat.Prime 140707201 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (5, 2), (14657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14657 .nil)))) (by decide +kernel)
private theorem row2964 : Covered 2964 2965 :=
  one (certified_pair (j:=2964) (d:=159) p140706883 p140707201 (by decide +kernel))
private theorem p140801849 : Nat.Prime 140801849 :=
  certified_prime (a:=7) (f:=[(2, 3), (11, 1), (47, 1), (59, 1), (577, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p59 (.cons p577 .nil))))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p37993 : Nat.Prime 37993 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p1583 .nil))) (by decide +kernel)
private theorem p140802059 : Nat.Prime 140802059 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (109, 1), (37993, 1)]) (.cons p2 (.cons p17 (.cons p109 (.cons p37993 .nil)))) (by decide +kernel)
private theorem row2965 : Covered 2965 2966 :=
  one (certified_pair (j:=2965) (d:=105) p140801849 p140802059 (by decide +kernel))
private theorem p140896757 : Nat.Prime 140896757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 2), (13, 1), (457, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p457 .nil))))) (by decide +kernel)
private theorem p70448519 : Nat.Prime 70448519 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (307, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p307 (.cons p443 .nil))))) (by decide +kernel)
private theorem p140897039 : Nat.Prime 140897039 :=
  certified_prime (a:=29) (f:=[(2, 1), (70448519, 1)]) (.cons p2 (.cons p70448519 .nil)) (by decide +kernel)
private theorem row2966 : Covered 2966 2967 :=
  one (certified_pair (j:=2966) (d:=141) p140896757 p140897039 (by decide +kernel))
private theorem p140991601 : Nat.Prime 140991601 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (293, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p401 .nil))))) (by decide +kernel)
private theorem p122389 : Nat.Prime 122389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p7832897 : Nat.Prime 7832897 :=
  certified_prime (a:=3) (f:=[(2, 6), (122389, 1)]) (.cons p2 (.cons p122389 .nil)) (by decide +kernel)
private theorem p140992147 : Nat.Prime 140992147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7832897, 1)]) (.cons p2 (.cons p3 (.cons p7832897 .nil))) (by decide +kernel)
private theorem row2967 : Covered 2967 2968 :=
  one (certified_pair (j:=2967) (d:=273) p140991601 p140992147 (by decide +kernel))
private theorem p12437 : Nat.Prime 12437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3109, 1)]) (.cons p2 (.cons p3109 .nil)) (by decide +kernel)
private theorem p99497 : Nat.Prime 99497 :=
  certified_prime (a:=3) (f:=[(2, 3), (12437, 1)]) (.cons p2 (.cons p12437 .nil)) (by decide +kernel)
private theorem p141086747 : Nat.Prime 141086747 :=
  certified_prime (a:=2) (f:=[(2, 1), (709, 1), (99497, 1)]) (.cons p2 (.cons p709 (.cons p99497 .nil))) (by decide +kernel)
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p141087017 : Nat.Prime 141087017 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (311, 1), (8101, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p8101 .nil)))) (by decide +kernel)
private theorem row2968 : Covered 2968 2969 :=
  one (certified_pair (j:=2968) (d:=135) p141086747 p141087017 (by decide +kernel))
private theorem p588257 : Nat.Prime 588257 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (593, 1)]) (.cons p2 (.cons p31 (.cons p593 .nil))) (by decide +kernel)
private theorem p3529543 : Nat.Prime 3529543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (588257, 1)]) (.cons p2 (.cons p3 (.cons p588257 .nil))) (by decide +kernel)
private theorem p141181721 : Nat.Prime 141181721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3529543, 1)]) (.cons p2 (.cons p5 (.cons p3529543 .nil))) (by decide +kernel)
private theorem p119849 : Nat.Prime 119849 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (211, 1)]) (.cons p2 (.cons p71 (.cons p211 .nil))) (by decide +kernel)
private theorem p141182123 : Nat.Prime 141182123 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (119849, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p119849 .nil)))) (by decide +kernel)
private theorem row2969 : Covered 2969 2970 :=
  one (certified_pair (j:=2969) (d:=201) p141181721 p141182123 (by decide +kernel))
private theorem p141276991 : Nat.Prime 141276991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (163, 1), (167, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p167 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p141276997 : Nat.Prime 141276997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (283, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem row2970 : Covered 2970 2971 :=
  one (certified_pair (j:=2970) (d:=3) p141276991 p141276997 (by decide +kernel))
private theorem p82193 : Nat.Prime 82193 :=
  certified_prime (a:=5) (f:=[(2, 4), (11, 1), (467, 1)]) (.cons p2 (.cons p11 (.cons p467 .nil))) (by decide +kernel)
private theorem p70685981 : Nat.Prime 70685981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (82193, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p82193 .nil)))) (by decide +kernel)
private theorem p141371963 : Nat.Prime 141371963 :=
  certified_prime (a:=2) (f:=[(2, 1), (70685981, 1)]) (.cons p2 (.cons p70685981 .nil)) (by decide +kernel)
private theorem p17671529 : Nat.Prime 17671529 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (281, 1), (1123, 1)]) (.cons p2 (.cons p7 (.cons p281 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p141372233 : Nat.Prime 141372233 :=
  certified_prime (a:=3) (f:=[(2, 3), (17671529, 1)]) (.cons p2 (.cons p17671529 .nil)) (by decide +kernel)
private theorem row2971 : Covered 2971 2972 :=
  one (certified_pair (j:=2971) (d:=135) p141371963 p141372233 (by decide +kernel))
private theorem p141467201 : Nat.Prime 141467201 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 2), (7, 1), (17, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p743 .nil))))) (by decide +kernel)
private theorem p141467267 : Nat.Prime 141467267 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (593, 1), (1181, 1)]) (.cons p2 (.cons p101 (.cons p593 (.cons p1181 .nil)))) (by decide +kernel)
private theorem row2972 : Covered 2972 2973 :=
  one (certified_pair (j:=2972) (d:=33) p141467201 p141467267 (by decide +kernel))
private theorem p17713 : Nat.Prime 17713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p141562297 : Nat.Prime 141562297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (17713, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p17713 .nil)))) (by decide +kernel)
private theorem p43133 : Nat.Prime 43133 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (263, 1)]) (.cons p2 (.cons p41 (.cons p263 .nil))) (by decide +kernel)
private theorem p141562507 : Nat.Prime 141562507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (547, 1), (43133, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p43133 .nil)))) (by decide +kernel)
private theorem row2973 : Covered 2973 2974 :=
  one (certified_pair (j:=2973) (d:=105) p141562297 p141562507 (by decide +kernel))
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p795829 : Nat.Prime 795829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (6029, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6029 .nil)))) (by decide +kernel)
private theorem p141657563 : Nat.Prime 141657563 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (795829, 1)]) (.cons p2 (.cons p89 (.cons p795829 .nil))) (by decide +kernel)
private theorem p3541441 : Nat.Prime 3541441 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p141657641 : Nat.Prime 141657641 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (3541441, 1)]) (.cons p2 (.cons p5 (.cons p3541441 .nil))) (by decide +kernel)
private theorem row2974 : Covered 2974 2975 :=
  one (certified_pair (j:=2974) (d:=39) p141657563 p141657641 (by decide +kernel))
private theorem p10125197 : Nat.Prime 10125197 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (107, 1), (577, 1)]) (.cons p2 (.cons p41 (.cons p107 (.cons p577 .nil)))) (by decide +kernel)
private theorem p141752759 : Nat.Prime 141752759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (10125197, 1)]) (.cons p2 (.cons p7 (.cons p10125197 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p78577 : Nat.Prime 78577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p1637 .nil))) (by decide +kernel)
private theorem p141752909 : Nat.Prime 141752909 :=
  certified_prime (a:=10) (f:=[(2, 2), (11, 1), (41, 1), (78577, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p78577 .nil)))) (by decide +kernel)
private theorem row2975 : Covered 2975 2976 :=
  one (certified_pair (j:=2975) (d:=75) p141752759 p141752909 (by decide +kernel))
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p909281 : Nat.Prime 909281 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (5683, 1)]) (.cons p2 (.cons p5 (.cons p5683 .nil))) (by decide +kernel)
private theorem p23641307 : Nat.Prime 23641307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (909281, 1)]) (.cons p2 (.cons p13 (.cons p909281 .nil))) (by decide +kernel)
private theorem p141847843 : Nat.Prime 141847843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23641307, 1)]) (.cons p2 (.cons p3 (.cons p23641307 .nil))) (by decide +kernel)
private theorem p141848353 : Nat.Prime 141848353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (53, 1), (9293, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p9293 .nil)))) (by decide +kernel)
private theorem row2976 : Covered 2976 2977 :=
  one (certified_pair (j:=2976) (d:=255) p141847843 p141848353 (by decide +kernel))
private theorem p466919 : Nat.Prime 466919 :=
  certified_prime (a:=13) (f:=[(2, 1), (157, 1), (1487, 1)]) (.cons p2 (.cons p157 (.cons p1487 .nil))) (by decide +kernel)
private theorem p70971689 : Nat.Prime 70971689 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (466919, 1)]) (.cons p2 (.cons p19 (.cons p466919 .nil))) (by decide +kernel)
private theorem p141943379 : Nat.Prime 141943379 :=
  certified_prime (a:=2) (f:=[(2, 1), (70971689, 1)]) (.cons p2 (.cons p70971689 .nil)) (by decide +kernel)
private theorem p112297 : Nat.Prime 112297 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (4679, 1)]) (.cons p2 (.cons p3 (.cons p4679 .nil))) (by decide +kernel)
private theorem p141943409 : Nat.Prime 141943409 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (112297, 1)]) (.cons p2 (.cons p79 (.cons p112297 .nil))) (by decide +kernel)
private theorem row2977 : Covered 2977 2978 :=
  one (certified_pair (j:=2977) (d:=15) p141943379 p141943409 (by decide +kernel))
private theorem p142038527 : Nat.Prime 142038527 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (67, 1), (163, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p163 (.cons p929 .nil))))) (by decide +kernel)
private theorem p369893 : Nat.Prime 369893 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1), (157, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p157 .nil)))) (by decide +kernel)
private theorem p35509729 : Nat.Prime 35509729 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (369893, 1)]) (.cons p2 (.cons p3 (.cons p369893 .nil))) (by decide +kernel)
private theorem p142038917 : Nat.Prime 142038917 :=
  certified_prime (a:=2) (f:=[(2, 2), (35509729, 1)]) (.cons p2 (.cons p35509729 .nil)) (by decide +kernel)
private theorem row2978 : Covered 2978 2979 :=
  one (certified_pair (j:=2978) (d:=195) p142038527 p142038917 (by decide +kernel))
private theorem p124679 : Nat.Prime 124679 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (19, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p142134061 : Nat.Prime 142134061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (124679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p124679 .nil))))) (by decide +kernel)
private theorem p142134103 : Nat.Prime 142134103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 2), (2417, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2417 .nil)))) (by decide +kernel)
private theorem row2979 : Covered 2979 2980 :=
  one (certified_pair (j:=2979) (d:=21) p142134061 p142134103 (by decide +kernel))
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p21821 : Nat.Prime 21821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1091, 1)]) (.cons p2 (.cons p5 (.cons p1091 .nil))) (by decide +kernel)
private theorem p142229279 : Nat.Prime 142229279 :=
  certified_prime (a:=11) (f:=[(2, 1), (3259, 1), (21821, 1)]) (.cons p2 (.cons p3259 (.cons p21821 .nil))) (by decide +kernel)
private theorem p14071 : Nat.Prime 14071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 .nil))))) (by decide +kernel)
private theorem p142229669 : Nat.Prime 142229669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 2), (14071, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p14071 .nil)))) (by decide +kernel)
private theorem row2980 : Covered 2980 2981 :=
  one (certified_pair (j:=2980) (d:=195) p142229279 p142229669 (by decide +kernel))
private theorem p142324757 : Nat.Prime 142324757 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (59, 1), (101, 1), (853, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p101 (.cons p853 .nil))))) (by decide +kernel)
private theorem p1002289 : Nat.Prime 1002289 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p157 .nil))))) (by decide +kernel)
private theorem p142325039 : Nat.Prime 142325039 :=
  certified_prime (a:=23) (f:=[(2, 1), (71, 1), (1002289, 1)]) (.cons p2 (.cons p71 (.cons p1002289 .nil))) (by decide +kernel)
private theorem row2981 : Covered 2981 2982 :=
  one (certified_pair (j:=2981) (d:=141) p142324757 p142325039 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p23736683 : Nat.Prime 23736683 :=
  certified_prime (a:=2) (f:=[(2, 1), (2609, 1), (4549, 1)]) (.cons p2 (.cons p2609 (.cons p4549 .nil))) (by decide +kernel)
private theorem p142420099 : Nat.Prime 142420099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23736683, 1)]) (.cons p2 (.cons p3 (.cons p23736683 .nil))) (by decide +kernel)
private theorem p11239 : Nat.Prime 11239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p142420609 : Nat.Prime 142420609 :=
  certified_prime (a:=26) (f:=[(2, 7), (3, 2), (11, 1), (11239, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11239 .nil)))) (by decide +kernel)
private theorem row2982 : Covered 2982 2983 :=
  one (certified_pair (j:=2982) (d:=255) p142420099 p142420609 (by decide +kernel))
private theorem p185567 : Nat.Prime 185567 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1113403 : Nat.Prime 1113403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (185567, 1)]) (.cons p2 (.cons p3 (.cons p185567 .nil))) (by decide +kernel)
private theorem p4453613 : Nat.Prime 4453613 :=
  certified_prime (a:=2) (f:=[(2, 2), (1113403, 1)]) (.cons p2 (.cons p1113403 .nil)) (by decide +kernel)
private theorem p142515617 : Nat.Prime 142515617 :=
  certified_prime (a:=3) (f:=[(2, 5), (4453613, 1)]) (.cons p2 (.cons p4453613 .nil)) (by decide +kernel)
private theorem p54437 : Nat.Prime 54437 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (439, 1)]) (.cons p2 (.cons p31 (.cons p439 .nil))) (by decide +kernel)
private theorem p142516067 : Nat.Prime 142516067 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (54437, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p54437 .nil))))) (by decide +kernel)
private theorem row2983 : Covered 2983 2984 :=
  one (certified_pair (j:=2983) (d:=225) p142515617 p142516067 (by decide +kernel))
private theorem p142611173 : Nat.Prime 142611173 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (251, 1), (349, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p251 (.cons p349 .nil))))) (by decide +kernel)
private theorem p142611551 : Nat.Prime 142611551 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 2), (1049, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p1049 (.cons p2719 .nil)))) (by decide +kernel)
private theorem row2984 : Covered 2984 2985 :=
  one (certified_pair (j:=2984) (d:=189) p142611173 p142611551 (by decide +kernel))
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p169889 : Nat.Prime 169889 :=
  certified_prime (a:=3) (f:=[(2, 5), (5309, 1)]) (.cons p2 (.cons p5309 .nil)) (by decide +kernel)
private theorem p2378447 : Nat.Prime 2378447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (169889, 1)]) (.cons p2 (.cons p7 (.cons p169889 .nil))) (by decide +kernel)
private theorem p142706821 : Nat.Prime 142706821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2378447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2378447 .nil)))) (by decide +kernel)
private theorem p609859 : Nat.Prime 609859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p142707007 : Nat.Prime 142707007 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (609859, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p609859 .nil)))) (by decide +kernel)
private theorem row2985 : Covered 2985 2986 :=
  one (certified_pair (j:=2985) (d:=93) p142706821 p142707007 (by decide +kernel))
private theorem p1622749 : Nat.Prime 1622749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p499 .nil)))) (by decide +kernel)
private theorem p142801913 : Nat.Prime 142801913 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1622749, 1)]) (.cons p2 (.cons p11 (.cons p1622749 .nil))) (by decide +kernel)
private theorem p142803083 : Nat.Prime 142803083 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (383, 1), (4547, 1)]) (.cons p2 (.cons p41 (.cons p383 (.cons p4547 .nil)))) (by decide +kernel)
private theorem row2986 : Covered 2986 2987 :=
  one (certified_pair (j:=2986) (d:=585) p142801913 p142803083 (by decide +kernel))
private theorem p3572449 : Nat.Prime 3572449 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (11, 1), (17, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p199 .nil))))) (by decide +kernel)
private theorem p142897961 : Nat.Prime 142897961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3572449, 1)]) (.cons p2 (.cons p5 (.cons p3572449 .nil))) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p105227 : Nat.Prime 105227 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4783, 1)]) (.cons p2 (.cons p11 (.cons p4783 .nil))) (by decide +kernel)
private theorem p142898267 : Nat.Prime 142898267 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (97, 1), (105227, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p105227 .nil)))) (by decide +kernel)
private theorem row2987 : Covered 2987 2988 :=
  one (certified_pair (j:=2987) (d:=153) p142897961 p142898267 (by decide +kernel))
private theorem p15277 : Nat.Prime 15277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p916621 : Nat.Prime 916621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (15277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15277 .nil)))) (by decide +kernel)
private theorem p142992877 : Nat.Prime 142992877 :=
  certified_prime (a:=23) (f:=[(2, 2), (3, 1), (13, 1), (916621, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p916621 .nil)))) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p46457 : Nat.Prime 46457 :=
  certified_prime (a:=3) (f:=[(2, 3), (5807, 1)]) (.cons p2 (.cons p5807 .nil)) (by decide +kernel)
private theorem p142994647 : Nat.Prime 142994647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (46457, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p46457 .nil)))) (by decide +kernel)
private theorem row2988 : Covered 2988 2989 :=
  one (certified_pair (j:=2988) (d:=885) p142992877 p142994647 (by decide +kernel))
private theorem p13499 : Nat.Prime 13499 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p17 (.cons p397 .nil))) (by decide +kernel)
private theorem p71544701 : Nat.Prime 71544701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (53, 1), (13499, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p13499 .nil)))) (by decide +kernel)
private theorem p143089403 : Nat.Prime 143089403 :=
  certified_prime (a:=2) (f:=[(2, 1), (71544701, 1)]) (.cons p2 (.cons p71544701 .nil)) (by decide +kernel)
private theorem p143089481 : Nat.Prime 143089481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (293, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p293 (.cons p421 .nil))))) (by decide +kernel)
private theorem row2989 : Covered 2989 2990 :=
  one (certified_pair (j:=2989) (d:=39) p143089403 p143089481 (by decide +kernel))
private theorem p143185127 : Nat.Prime 143185127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (149, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p149 (.cons p827 .nil))))) (by decide +kernel)
private theorem p143185181 : Nat.Prime 143185181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (173, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p173 (.cons p1427 .nil))))) (by decide +kernel)
private theorem row2990 : Covered 2990 2991 :=
  one (certified_pair (j:=2990) (d:=27) p143185127 p143185181 (by decide +kernel))
private theorem p143280817 : Nat.Prime 143280817 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (43, 1), (47, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p47 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p143280979 : Nat.Prime 143280979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (239, 1), (2437, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p239 (.cons p2437 .nil))))) (by decide +kernel)
private theorem row2991 : Covered 2991 2992 :=
  one (certified_pair (j:=2991) (d:=81) p143280817 p143280979 (by decide +kernel))
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p143376659 : Nat.Prime 143376659 :=
  certified_prime (a:=2) (f:=[(2, 1), (4943, 1), (14503, 1)]) (.cons p2 (.cons p4943 (.cons p14503 .nil))) (by decide +kernel)
private theorem p98473 : Nat.Prime 98473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p373 .nil)))) (by decide +kernel)
private theorem p143376689 : Nat.Prime 143376689 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (98473, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p98473 .nil)))) (by decide +kernel)
private theorem row2992 : Covered 2992 2993 :=
  one (certified_pair (j:=2992) (d:=15) p143376659 p143376689 (by decide +kernel))
private theorem p34739 : Nat.Prime 34739 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (1579, 1)]) (.cons p2 (.cons p11 (.cons p1579 .nil))) (by decide +kernel)
private theorem p143472071 : Nat.Prime 143472071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (34739, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p34739 .nil))))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p8221 : Nat.Prime 8221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p143472893 : Nat.Prime 143472893 :=
  certified_prime (a:=2) (f:=[(2, 2), (4363, 1), (8221, 1)]) (.cons p2 (.cons p4363 (.cons p8221 .nil))) (by decide +kernel)
private theorem row2993 : Covered 2993 2994 :=
  one (certified_pair (j:=2993) (d:=411) p143472071 p143472893 (by decide +kernel))
private theorem p181273 : Nat.Prime 181273 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3988007 : Nat.Prime 3988007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (181273, 1)]) (.cons p2 (.cons p11 (.cons p181273 .nil))) (by decide +kernel)
private theorem p143568253 : Nat.Prime 143568253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3988007, 1)]) (.cons p2 (.cons p3 (.cons p3988007 .nil))) (by decide +kernel)
private theorem p143568391 : Nat.Prime 143568391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (71, 1), (9629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 (.cons p9629 .nil)))))) (by decide +kernel)
private theorem row2994 : Covered 2994 2995 :=
  one (certified_pair (j:=2994) (d:=69) p143568253 p143568391 (by decide +kernel))
private theorem p143664029 : Nat.Prime 143664029 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (61, 1), (79, 1), (257, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p79 (.cons p257 .nil))))) (by decide +kernel)
private theorem p33457 : Nat.Prime 33457 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p143664359 : Nat.Prime 143664359 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (113, 1), (33457, 1)]) (.cons p2 (.cons p19 (.cons p113 (.cons p33457 .nil)))) (by decide +kernel)
private theorem row2995 : Covered 2995 2996 :=
  one (certified_pair (j:=2995) (d:=165) p143664029 p143664359 (by decide +kernel))
private theorem p123931 : Nat.Prime 123931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1239311 : Nat.Prime 1239311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (123931, 1)]) (.cons p2 (.cons p5 (.cons p123931 .nil))) (by decide +kernel)
private theorem p143760077 : Nat.Prime 143760077 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (1239311, 1)]) (.cons p2 (.cons p29 (.cons p1239311 .nil))) (by decide +kernel)
private theorem p12323 : Nat.Prime 12323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p61 (.cons p101 .nil))) (by decide +kernel)
private theorem p143760119 : Nat.Prime 143760119 :=
  certified_prime (a:=17) (f:=[(2, 1), (19, 1), (307, 1), (12323, 1)]) (.cons p2 (.cons p19 (.cons p307 (.cons p12323 .nil)))) (by decide +kernel)
private theorem row2996 : Covered 2996 2997 :=
  one (certified_pair (j:=2996) (d:=21) p143760077 p143760119 (by decide +kernel))
private theorem p7991981 : Nat.Prime 7991981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (43, 1), (9293, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p9293 .nil)))) (by decide +kernel)
private theorem p143855659 : Nat.Prime 143855659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7991981, 1)]) (.cons p2 (.cons p3 (.cons p7991981 .nil))) (by decide +kernel)
private theorem p26879 : Nat.Prime 26879 :=
  certified_prime (a:=13) (f:=[(2, 1), (89, 1), (151, 1)]) (.cons p2 (.cons p89 (.cons p151 .nil))) (by decide +kernel)
private theorem p143856409 : Nat.Prime 143856409 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (223, 1), (26879, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p26879 .nil)))) (by decide +kernel)
private theorem row2997 : Covered 2997 2998 :=
  one (certified_pair (j:=2997) (d:=375) p143855659 p143856409 (by decide +kernel))
private theorem p2998999 : Nat.Prime 2998999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p79 .nil))))) (by decide +kernel)
private theorem p35987989 : Nat.Prime 35987989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2998999, 1)]) (.cons p2 (.cons p3 (.cons p2998999 .nil))) (by decide +kernel)
private theorem p143951957 : Nat.Prime 143951957 :=
  certified_prime (a:=2) (f:=[(2, 2), (35987989, 1)]) (.cons p2 (.cons p35987989 .nil)) (by decide +kernel)
private theorem p143952047 : Nat.Prime 143952047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (43, 2), (67, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p67 (.cons p83 .nil))))) (by decide +kernel)
private theorem row2998 : Covered 2998 2999 :=
  one (certified_pair (j:=2998) (d:=45) p143951957 p143952047 (by decide +kernel))
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p379073 : Nat.Prime 379073 :=
  certified_prime (a:=3) (f:=[(2, 6), (5923, 1)]) (.cons p2 (.cons p5923 .nil)) (by decide +kernel)
private theorem p144047741 : Nat.Prime 144047741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (379073, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p379073 .nil)))) (by decide +kernel)
private theorem p476981 : Nat.Prime 476981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3407, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3407 .nil)))) (by decide +kernel)
private theorem p144048263 : Nat.Prime 144048263 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (476981, 1)]) (.cons p2 (.cons p151 (.cons p476981 .nil))) (by decide +kernel)
private theorem row2999 : Covered 2999 3000 :=
  one (certified_pair (j:=2999) (d:=261) p144047741 p144048263 (by decide +kernel))
private theorem p121949 : Nat.Prime 121949 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (709, 1)]) (.cons p2 (.cons p43 (.cons p709 .nil))) (by decide +kernel)
private theorem p144143719 : Nat.Prime 144143719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (197, 1), (121949, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p121949 .nil)))) (by decide +kernel)
private theorem p144144349 : Nat.Prime 144144349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (383, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p383 (.cons p397 .nil))))) (by decide +kernel)
private theorem row3000 : Covered 3000 3001 :=
  one (certified_pair (j:=3000) (d:=315) p144143719 p144144349 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p144240059 : Nat.Prime 144240059 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1627, 1), (2333, 1)]) (.cons p2 (.cons p19 (.cons p1627 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p144240137 : Nat.Prime 144240137 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (109, 1), (3121, 1)]) (.cons p2 (.cons p53 (.cons p109 (.cons p3121 .nil)))) (by decide +kernel)
private theorem row3001 : Covered 3001 3002 :=
  one (certified_pair (j:=3001) (d:=39) p144240059 p144240137 (by decide +kernel))
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p53897 : Nat.Prime 53897 :=
  certified_prime (a:=3) (f:=[(2, 3), (6737, 1)]) (.cons p2 (.cons p6737 .nil)) (by decide +kernel)
private theorem p144336167 : Nat.Prime 144336167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (103, 1), (53897, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p53897 .nil)))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p144336221 : Nat.Prime 144336221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (433, 1), (2381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p433 (.cons p2381 .nil))))) (by decide +kernel)
private theorem row3002 : Covered 3002 3003 :=
  one (certified_pair (j:=3002) (d:=27) p144336167 p144336221 (by decide +kernel))
private theorem p17293 : Nat.Prime 17293 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p144431137 : Nat.Prime 144431137 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (29, 1), (17293, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p17293 .nil)))) (by decide +kernel)
private theorem p15017 : Nat.Prime 15017 :=
  certified_prime (a:=3) (f:=[(2, 3), (1877, 1)]) (.cons p2 (.cons p1877 .nil)) (by decide +kernel)
private theorem p144433507 : Nat.Prime 144433507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (229, 1), (15017, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 (.cons p15017 .nil))))) (by decide +kernel)
private theorem row3003 : Covered 3003 3004 :=
  one (certified_pair (j:=3003) (d:=1185) p144431137 p144433507 (by decide +kernel))
private theorem p144528473 : Nat.Prime 144528473 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (433, 1), (3793, 1)]) (.cons p2 (.cons p11 (.cons p433 (.cons p3793 .nil)))) (by decide +kernel)
private theorem p22133 : Nat.Prime 22133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (503, 1)]) (.cons p2 (.cons p11 (.cons p503 .nil))) (by decide +kernel)
private theorem p144528491 : Nat.Prime 144528491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (653, 1), (22133, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p22133 .nil)))) (by decide +kernel)
private theorem row3004 : Covered 3004 3005 :=
  one (certified_pair (j:=3004) (d:=9) p144528473 p144528491 (by decide +kernel))
private theorem p122149 : Nat.Prime 122149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p72312209 : Nat.Prime 72312209 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (122149, 1)]) (.cons p2 (.cons p37 (.cons p122149 .nil))) (by decide +kernel)
private theorem p144624419 : Nat.Prime 144624419 :=
  certified_prime (a:=2) (f:=[(2, 1), (72312209, 1)]) (.cons p2 (.cons p72312209 .nil)) (by decide +kernel)
private theorem p6091 : Nat.Prime 6091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p645647 : Nat.Prime 645647 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (6091, 1)]) (.cons p2 (.cons p53 (.cons p6091 .nil))) (by decide +kernel)
private theorem p144624929 : Nat.Prime 144624929 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (645647, 1)]) (.cons p2 (.cons p7 (.cons p645647 .nil))) (by decide +kernel)
private theorem row3005 : Covered 3005 3006 :=
  one (certified_pair (j:=3005) (d:=255) p144624419 p144624929 (by decide +kernel))
private theorem p463849 : Nat.Prime 463849 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p251 .nil))))) (by decide +kernel)
private theorem p144720889 : Nat.Prime 144720889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (463849, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p463849 .nil)))) (by decide +kernel)
private theorem p2192741 : Nat.Prime 2192741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (9967, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p9967 .nil)))) (by decide +kernel)
private theorem p144720907 : Nat.Prime 144720907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (2192741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2192741 .nil)))) (by decide +kernel)
private theorem row3006 : Covered 3006 3007 :=
  one (certified_pair (j:=3006) (d:=9) p144720889 p144720907 (by decide +kernel))
private theorem p1810213 : Nat.Prime 1810213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (251, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p601 .nil)))) (by decide +kernel)
private theorem p7240853 : Nat.Prime 7240853 :=
  certified_prime (a:=2) (f:=[(2, 2), (1810213, 1)]) (.cons p2 (.cons p1810213 .nil)) (by decide +kernel)
private theorem p144817061 : Nat.Prime 144817061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7240853, 1)]) (.cons p2 (.cons p5 (.cons p7240853 .nil))) (by decide +kernel)
private theorem p144817247 : Nat.Prime 144817247 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 2), (23, 1), (47, 1), (1367, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 (.cons p1367 .nil))))) (by decide +kernel)
private theorem row3007 : Covered 3007 3008 :=
  one (certified_pair (j:=3007) (d:=93) p144817061 p144817247 (by decide +kernel))
private theorem p724567 : Nat.Prime 724567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (197, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p613 .nil)))) (by decide +kernel)
private theorem p7245671 : Nat.Prime 7245671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (724567, 1)]) (.cons p2 (.cons p5 (.cons p724567 .nil))) (by decide +kernel)
private theorem p144913421 : Nat.Prime 144913421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7245671, 1)]) (.cons p2 (.cons p5 (.cons p7245671 .nil))) (by decide +kernel)
private theorem p72456731 : Nat.Prime 72456731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (113, 1), (1733, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p113 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p144913463 : Nat.Prime 144913463 :=
  certified_prime (a:=5) (f:=[(2, 1), (72456731, 1)]) (.cons p2 (.cons p72456731 .nil)) (by decide +kernel)
private theorem row3008 : Covered 3008 3009 :=
  one (certified_pair (j:=3008) (d:=21) p144913421 p144913463 (by decide +kernel))
private theorem p23929 : Nat.Prime 23929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p145009741 : Nat.Prime 145009741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (101, 1), (23929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p23929 .nil))))) (by decide +kernel)
private theorem p8056099 : Nat.Prime 8056099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (223, 2)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p145009783 : Nat.Prime 145009783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (8056099, 1)]) (.cons p2 (.cons p3 (.cons p8056099 .nil))) (by decide +kernel)
private theorem row3009 : Covered 3009 3010 :=
  one (certified_pair (j:=3009) (d:=21) p145009741 p145009783 (by decide +kernel))
private theorem p9069113 : Nat.Prime 9069113 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (29, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p31 (.cons p97 .nil))))) (by decide +kernel)
private theorem p18138227 : Nat.Prime 18138227 :=
  certified_prime (a:=2) (f:=[(2, 1), (9069113, 1)]) (.cons p2 (.cons p9069113 .nil)) (by decide +kernel)
private theorem p145105817 : Nat.Prime 145105817 :=
  certified_prime (a:=3) (f:=[(2, 3), (18138227, 1)]) (.cons p2 (.cons p18138227 .nil)) (by decide +kernel)
private theorem p145106411 : Nat.Prime 145106411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (83, 1), (2213, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p83 (.cons p2213 .nil))))) (by decide +kernel)
private theorem row3010 : Covered 3010 3011 :=
  one (certified_pair (j:=3010) (d:=297) p145105817 p145106411 (by decide +kernel))
private theorem p37813 : Nat.Prime 37813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p453757 : Nat.Prime 453757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37813, 1)]) (.cons p2 (.cons p3 (.cons p37813 .nil))) (by decide +kernel)
private theorem p4537571 : Nat.Prime 4537571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (453757, 1)]) (.cons p2 (.cons p5 (.cons p453757 .nil))) (by decide +kernel)
private theorem p145202273 : Nat.Prime 145202273 :=
  certified_prime (a:=3) (f:=[(2, 5), (4537571, 1)]) (.cons p2 (.cons p4537571 .nil)) (by decide +kernel)
private theorem p195691 : Nat.Prime 195691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p593 .nil))))) (by decide +kernel)
private theorem p145202723 : Nat.Prime 145202723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (195691, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p195691 .nil)))) (by decide +kernel)
private theorem row3011 : Covered 3011 3012 :=
  one (certified_pair (j:=3011) (d:=225) p145202273 p145202723 (by decide +kernel))
private theorem p96097 : Nat.Prime 96097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p1729747 : Nat.Prime 1729747 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (96097, 1)]) (.cons p2 (.cons p3 (.cons p96097 .nil))) (by decide +kernel)
private theorem p145298749 : Nat.Prime 145298749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (1729747, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1729747 .nil)))) (by decide +kernel)
private theorem p807217 : Nat.Prime 807217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (67, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p251 .nil)))) (by decide +kernel)
private theorem p8072171 : Nat.Prime 8072171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (807217, 1)]) (.cons p2 (.cons p5 (.cons p807217 .nil))) (by decide +kernel)
private theorem p145299079 : Nat.Prime 145299079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8072171, 1)]) (.cons p2 (.cons p3 (.cons p8072171 .nil))) (by decide +kernel)
private theorem row3012 : Covered 3012 3013 :=
  one (certified_pair (j:=3012) (d:=165) p145298749 p145299079 (by decide +kernel))
private theorem p145394321 : Nat.Prime 145394321 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (1151, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1151 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p33641 : Nat.Prime 33641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p145396403 : Nat.Prime 145396403 :=
  certified_prime (a:=2) (f:=[(2, 1), (2161, 1), (33641, 1)]) (.cons p2 (.cons p2161 (.cons p33641 .nil))) (by decide +kernel)
private theorem row3013 : Covered 3013 3014 :=
  one (certified_pair (j:=3013) (d:=1041) p145394321 p145396403 (by decide +kernel))
private theorem p145491251 : Nat.Prime 145491251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (239, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p487 .nil)))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p3037 .nil))) (by decide +kernel)
private theorem p145492433 : Nat.Prime 145492433 :=
  certified_prime (a:=3) (f:=[(2, 4), (499, 1), (18223, 1)]) (.cons p2 (.cons p499 (.cons p18223 .nil))) (by decide +kernel)
private theorem row3014 : Covered 3014 3015 :=
  one (certified_pair (j:=3014) (d:=591) p145491251 p145492433 (by decide +kernel))
private theorem p216649 : Nat.Prime 216649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p145588129 : Nat.Prime 145588129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (7, 1), (216649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p216649 .nil)))) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p23399 : Nat.Prime 23399 :=
  certified_prime (a:=17) (f:=[(2, 1), (11699, 1)]) (.cons p2 (.cons p11699 .nil)) (by decide +kernel)
private theorem p145588579 : Nat.Prime 145588579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (61, 1), (23399, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p23399 .nil))))) (by decide +kernel)
private theorem row3015 : Covered 3015 3016 :=
  one (certified_pair (j:=3015) (d:=225) p145588129 p145588579 (by decide +kernel))
private theorem p14683 : Nat.Prime 14683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p2447 .nil))) (by decide +kernel)
private theorem p145684727 : Nat.Prime 145684727 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (41, 1), (14683, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p14683 .nil)))) (by decide +kernel)
private theorem p543601 : Nat.Prime 543601 :=
  certified_prime (a:=39) (f:=[(2, 4), (3, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p145685069 : Nat.Prime 145685069 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (543601, 1)]) (.cons p2 (.cons p67 (.cons p543601 .nil))) (by decide +kernel)
private theorem row3016 : Covered 3016 3017 :=
  one (certified_pair (j:=3016) (d:=171) p145684727 p145685069 (by decide +kernel))
private theorem p9111331 : Nat.Prime 9111331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (67, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p145781297 : Nat.Prime 145781297 :=
  certified_prime (a:=3) (f:=[(2, 4), (9111331, 1)]) (.cons p2 (.cons p9111331 .nil)) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p145781651 : Nat.Prime 145781651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (41, 1), (10159, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p10159 .nil))))) (by decide +kernel)
private theorem row3017 : Covered 3017 3018 :=
  one (certified_pair (j:=3017) (d:=177) p145781297 p145781651 (by decide +kernel))
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p145877911 : Nat.Prime 145877911 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (719, 1), (6763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p719 (.cons p6763 .nil))))) (by decide +kernel)
private theorem p145878253 : Nat.Prime 145878253 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (907, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p907 (.cons p1031 .nil))))) (by decide +kernel)
private theorem row3018 : Covered 3018 3019 :=
  one (certified_pair (j:=3018) (d:=171) p145877911 p145878253 (by decide +kernel))
private theorem p61231 : Nat.Prime 61231 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p157 .nil))))) (by decide +kernel)
private theorem p72987353 : Nat.Prime 72987353 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1), (61231, 1)]) (.cons p2 (.cons p149 (.cons p61231 .nil))) (by decide +kernel)
private theorem p145974707 : Nat.Prime 145974707 :=
  certified_prime (a:=2) (f:=[(2, 1), (72987353, 1)]) (.cons p2 (.cons p72987353 .nil)) (by decide +kernel)
private theorem p9123421 : Nat.Prime 9123421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (53, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p53 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p145974737 : Nat.Prime 145974737 :=
  certified_prime (a:=3) (f:=[(2, 4), (9123421, 1)]) (.cons p2 (.cons p9123421 .nil)) (by decide +kernel)
private theorem row3019 : Covered 3019 3020 :=
  one (certified_pair (j:=3019) (d:=15) p145974707 p145974737 (by decide +kernel))
private theorem p73035653 : Nat.Prime 73035653 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (269, 1), (659, 1)]) (.cons p2 (.cons p103 (.cons p269 (.cons p659 .nil)))) (by decide +kernel)
private theorem p146071307 : Nat.Prime 146071307 :=
  certified_prime (a:=2) (f:=[(2, 1), (73035653, 1)]) (.cons p2 (.cons p73035653 .nil)) (by decide +kernel)
private theorem p21481 : Nat.Prime 21481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p214811 : Nat.Prime 214811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (21481, 1)]) (.cons p2 (.cons p5 (.cons p21481 .nil))) (by decide +kernel)
private theorem p146071481 : Nat.Prime 146071481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (214811, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p214811 .nil)))) (by decide +kernel)
private theorem row3020 : Covered 3020 3021 :=
  one (certified_pair (j:=3020) (d:=87) p146071307 p146071481 (by decide +kernel))
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p4060211 : Nat.Prime 4060211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (5273, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p5273 .nil))))) (by decide +kernel)
private theorem p146167597 : Nat.Prime 146167597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4060211, 1)]) (.cons p2 (.cons p3 (.cons p4060211 .nil))) (by decide +kernel)
private theorem p23447 : Nat.Prime 23447 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (617, 1)]) (.cons p2 (.cons p19 (.cons p617 .nil))) (by decide +kernel)
private theorem p146168599 : Nat.Prime 146168599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1039, 1), (23447, 1)]) (.cons p2 (.cons p3 (.cons p1039 (.cons p23447 .nil)))) (by decide +kernel)
private theorem row3021 : Covered 3021 3022 :=
  one (certified_pair (j:=3021) (d:=501) p146167597 p146168599 (by decide +kernel))
private theorem p11903 : Nat.Prime 11903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p11 (.cons p541 .nil))) (by decide +kernel)
private theorem p285673 : Nat.Prime 285673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11903, 1)]) (.cons p2 (.cons p3 (.cons p11903 .nil))) (by decide +kernel)
private theorem p73132289 : Nat.Prime 73132289 :=
  certified_prime (a:=3) (f:=[(2, 8), (285673, 1)]) (.cons p2 (.cons p285673 .nil)) (by decide +kernel)
private theorem p146264579 : Nat.Prime 146264579 :=
  certified_prime (a:=2) (f:=[(2, 1), (73132289, 1)]) (.cons p2 (.cons p73132289 .nil)) (by decide +kernel)
private theorem p142837 : Nat.Prime 142837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11903, 1)]) (.cons p2 (.cons p3 (.cons p11903 .nil))) (by decide +kernel)
private theorem p146265089 : Nat.Prime 146265089 :=
  certified_prime (a:=3) (f:=[(2, 10), (142837, 1)]) (.cons p2 (.cons p142837 .nil)) (by decide +kernel)
private theorem row3022 : Covered 3022 3023 :=
  one (certified_pair (j:=3022) (d:=255) p146264579 p146265089 (by decide +kernel))
private theorem p72313 : Nat.Prime 72313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3326399 : Nat.Prime 3326399 :=
  certified_prime (a:=13) (f:=[(2, 1), (23, 1), (72313, 1)]) (.cons p2 (.cons p23 (.cons p72313 .nil))) (by decide +kernel)
private theorem p146361557 : Nat.Prime 146361557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (3326399, 1)]) (.cons p2 (.cons p11 (.cons p3326399 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p21323 : Nat.Prime 21323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1523, 1)]) (.cons p2 (.cons p7 (.cons p1523 .nil))) (by decide +kernel)
private theorem p255877 : Nat.Prime 255877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (21323, 1)]) (.cons p2 (.cons p3 (.cons p21323 .nil))) (by decide +kernel)
private theorem p73180823 : Nat.Prime 73180823 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (255877, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p255877 .nil)))) (by decide +kernel)
private theorem p146361647 : Nat.Prime 146361647 :=
  certified_prime (a:=5) (f:=[(2, 1), (73180823, 1)]) (.cons p2 (.cons p73180823 .nil)) (by decide +kernel)
private theorem row3023 : Covered 3023 3024 :=
  one (certified_pair (j:=3023) (d:=45) p146361557 p146361647 (by decide +kernel))
private theorem p34871 : Nat.Prime 34871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p317 .nil)))) (by decide +kernel)
private theorem p146458201 : Nat.Prime 146458201 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (34871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p34871 .nil))))) (by decide +kernel)
private theorem p189223 : Nat.Prime 189223 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p61 .nil))))) (by decide +kernel)
private theorem p146458603 : Nat.Prime 146458603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (189223, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p189223 .nil)))) (by decide +kernel)
private theorem row3024 : Covered 3024 3025 :=
  one (certified_pair (j:=3024) (d:=201) p146458201 p146458603 (by decide +kernel))
private theorem p190331 : Nat.Prime 190331 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2719 .nil)))) (by decide +kernel)
private theorem p146554871 : Nat.Prime 146554871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (190331, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p190331 .nil))))) (by decide +kernel)
private theorem p32027 : Nat.Prime 32027 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (239, 1)]) (.cons p2 (.cons p67 (.cons p239 .nil))) (by decide +kernel)
private theorem p3330809 : Nat.Prime 3330809 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (32027, 1)]) (.cons p2 (.cons p13 (.cons p32027 .nil))) (by decide +kernel)
private theorem p146555597 : Nat.Prime 146555597 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (3330809, 1)]) (.cons p2 (.cons p11 (.cons p3330809 .nil))) (by decide +kernel)
private theorem row3025 : Covered 3025 3026 :=
  one (certified_pair (j:=3025) (d:=363) p146554871 p146555597 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p1466519 : Nat.Prime 1466519 :=
  certified_prime (a:=13) (f:=[(2, 1), (397, 1), (1847, 1)]) (.cons p2 (.cons p397 (.cons p1847 .nil))) (by decide +kernel)
private theorem p73325951 : Nat.Prime 73325951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (1466519, 1)]) (.cons p2 (.cons p5 (.cons p1466519 .nil))) (by decide +kernel)
private theorem p146651903 : Nat.Prime 146651903 :=
  certified_prime (a:=5) (f:=[(2, 1), (73325951, 1)]) (.cons p2 (.cons p73325951 .nil)) (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p36663073 : Nat.Prime 36663073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (59, 1), (6473, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p6473 .nil)))) (by decide +kernel)
private theorem p146652293 : Nat.Prime 146652293 :=
  certified_prime (a:=2) (f:=[(2, 2), (36663073, 1)]) (.cons p2 (.cons p36663073 .nil)) (by decide +kernel)
private theorem row3026 : Covered 3026 3027 :=
  one (certified_pair (j:=3026) (d:=195) p146651903 p146652293 (by decide +kernel))
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p128053 : Nat.Prime 128053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3557, 1)]) (.cons p2 (.cons p3 (.cons p3557 .nil))) (by decide +kernel)
private theorem p146748739 : Nat.Prime 146748739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (128053, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p128053 .nil)))) (by decide +kernel)
private theorem p254773 : Nat.Prime 254773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 .nil)))) (by decide +kernel)
private theorem p146749249 : Nat.Prime 146749249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (254773, 1)]) (.cons p2 (.cons p3 (.cons p254773 .nil))) (by decide +kernel)
private theorem row3027 : Covered 3027 3028 :=
  one (certified_pair (j:=3027) (d:=255) p146748739 p146749249 (by decide +kernel))
private theorem p20149 : Nat.Prime 20149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p146845913 : Nat.Prime 146845913 :=
  certified_prime (a:=3) (f:=[(2, 3), (911, 1), (20149, 1)]) (.cons p2 (.cons p911 (.cons p20149 .nil))) (by decide +kernel)
private theorem p190709 : Nat.Prime 190709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (139, 1)]) (.cons p2 (.cons p7 (.cons p139 .nil))) (by decide +kernel)
private theorem p146845931 : Nat.Prime 146845931 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (190709, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p190709 .nil))))) (by decide +kernel)
private theorem row3028 : Covered 3028 3029 :=
  one (certified_pair (j:=3028) (d:=9) p146845913 p146845931 (by decide +kernel))
private theorem p18367847 : Nat.Prime 18367847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (23, 1), (29, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29 (.cons p281 .nil))))) (by decide +kernel)
private theorem p146942777 : Nat.Prime 146942777 :=
  certified_prime (a:=3) (f:=[(2, 3), (18367847, 1)]) (.cons p2 (.cons p18367847 .nil)) (by decide +kernel)
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p73471493 : Nat.Prime 73471493 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2), (13417, 1)]) (.cons p2 (.cons p37 (.cons p13417 .nil))) (by decide +kernel)
private theorem p146942987 : Nat.Prime 146942987 :=
  certified_prime (a:=2) (f:=[(2, 1), (73471493, 1)]) (.cons p2 (.cons p73471493 .nil)) (by decide +kernel)
private theorem row3029 : Covered 3029 3030 :=
  one (certified_pair (j:=3029) (d:=105) p146942777 p146942987 (by decide +kernel))
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p147039847 : Nat.Prime 147039847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2521, 1), (9721, 1)]) (.cons p2 (.cons p3 (.cons p2521 (.cons p9721 .nil)))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p70019 : Nat.Prime 70019 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (2693, 1)]) (.cons p2 (.cons p13 (.cons p2693 .nil))) (by decide +kernel)
private theorem p147039901 : Nat.Prime 147039901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (70019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p70019 .nil))))) (by decide +kernel)
private theorem row3030 : Covered 3030 3031 :=
  one (certified_pair (j:=3030) (d:=27) p147039847 p147039901 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p147136259 : Nat.Prime 147136259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (83, 1), (3067, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p3067 .nil)))) (by decide +kernel)
private theorem p147137537 : Nat.Prime 147137537 :=
  certified_prime (a:=3) (f:=[(2, 10), (7, 1), (13, 1), (1579, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1579 .nil)))) (by decide +kernel)
private theorem row3031 : Covered 3031 3032 :=
  one (certified_pair (j:=3031) (d:=639) p147136259 p147137537 (by decide +kernel))
private theorem p147233927 : Nat.Prime 147233927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (19, 1), (107, 1), (739, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p107 (.cons p739 .nil))))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p7361699 : Nat.Prime 7361699 :=
  certified_prime (a:=2) (f:=[(2, 1), (677, 1), (5437, 1)]) (.cons p2 (.cons p677 (.cons p5437 .nil))) (by decide +kernel)
private theorem p147233981 : Nat.Prime 147233981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7361699, 1)]) (.cons p2 (.cons p5 (.cons p7361699 .nil))) (by decide +kernel)
private theorem row3032 : Covered 3032 3033 :=
  one (certified_pair (j:=3032) (d:=27) p147233927 p147233981 (by decide +kernel))
private theorem p141937 : Nat.Prime 141937 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (2957, 1)]) (.cons p2 (.cons p3 (.cons p2957 .nil))) (by decide +kernel)
private theorem p147330607 : Nat.Prime 147330607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (173, 1), (141937, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p141937 .nil)))) (by decide +kernel)
private theorem p147331477 : Nat.Prime 147331477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (421, 1), (9721, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p9721 .nil)))) (by decide +kernel)
private theorem row3033 : Covered 3033 3034 :=
  one (certified_pair (j:=3033) (d:=435) p147330607 p147331477 (by decide +kernel))
private theorem p147427811 : Nat.Prime 147427811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (107, 1), (211, 1), (653, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p211 (.cons p653 .nil))))) (by decide +kernel)
private theorem p59833 : Nat.Prime 59833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p147428513 : Nat.Prime 147428513 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (59833, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p59833 .nil)))) (by decide +kernel)
private theorem row3034 : Covered 3034 3035 :=
  one (certified_pair (j:=3034) (d:=351) p147427811 p147428513 (by decide +kernel))
private theorem p16319 : Nat.Prime 16319 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p41 (.cons p199 .nil))) (by decide +kernel)
private theorem p130553 : Nat.Prime 130553 :=
  certified_prime (a:=3) (f:=[(2, 3), (16319, 1)]) (.cons p2 (.cons p16319 .nil)) (by decide +kernel)
private theorem p147524891 : Nat.Prime 147524891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (113, 1), (130553, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p130553 .nil)))) (by decide +kernel)
private theorem p26687 : Nat.Prime 26687 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1213, 1)]) (.cons p2 (.cons p11 (.cons p1213 .nil))) (by decide +kernel)
private theorem p147525737 : Nat.Prime 147525737 :=
  certified_prime (a:=3) (f:=[(2, 3), (691, 1), (26687, 1)]) (.cons p2 (.cons p691 (.cons p26687 .nil))) (by decide +kernel)
private theorem row3035 : Covered 3035 3036 :=
  one (certified_pair (j:=3035) (d:=423) p147524891 p147525737 (by decide +kernel))
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p147622399 : Nat.Prime 147622399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 3), (11, 1), (6521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p6521 .nil))))) (by decide +kernel)
private theorem p21101 : Nat.Prime 21101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p147622597 : Nat.Prime 147622597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (53, 1), (21101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p21101 .nil))))) (by decide +kernel)
private theorem row3036 : Covered 3036 3037 :=
  one (certified_pair (j:=3036) (d:=99) p147622399 p147622597 (by decide +kernel))
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11483 : Nat.Prime 11483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p68899 : Nat.Prime 68899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11483, 1)]) (.cons p2 (.cons p3 (.cons p11483 .nil))) (by decide +kernel)
private theorem p73859729 : Nat.Prime 73859729 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (68899, 1)]) (.cons p2 (.cons p67 (.cons p68899 .nil))) (by decide +kernel)
private theorem p147719459 : Nat.Prime 147719459 :=
  certified_prime (a:=2) (f:=[(2, 1), (73859729, 1)]) (.cons p2 (.cons p73859729 .nil)) (by decide +kernel)
private theorem p147719969 : Nat.Prime 147719969 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (29, 2), (499, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p499 .nil)))) (by decide +kernel)
private theorem row3037 : Covered 3037 3038 :=
  one (certified_pair (j:=3037) (d:=255) p147719459 p147719969 (by decide +kernel))
private theorem p684337 : Nat.Prime 684337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (53, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p269 .nil)))) (by decide +kernel)
private theorem p36954199 : Nat.Prime 36954199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (684337, 1)]) (.cons p2 (.cons p3 (.cons p684337 .nil))) (by decide +kernel)
private theorem p147816797 : Nat.Prime 147816797 :=
  certified_prime (a:=2) (f:=[(2, 2), (36954199, 1)]) (.cons p2 (.cons p36954199 .nil)) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p147817127 : Nat.Prime 147817127 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (283, 1), (1459, 1)]) (.cons p2 (.cons p179 (.cons p283 (.cons p1459 .nil)))) (by decide +kernel)
private theorem row3038 : Covered 3038 3039 :=
  one (certified_pair (j:=3038) (d:=165) p147816797 p147817127 (by decide +kernel))
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p147914167 : Nat.Prime 147914167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3701, 1), (6661, 1)]) (.cons p2 (.cons p3 (.cons p3701 (.cons p6661 .nil)))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p147914317 : Nat.Prime 147914317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (19, 1), (6553, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p6553 .nil))))) (by decide +kernel)
private theorem row3039 : Covered 3039 3040 :=
  one (certified_pair (j:=3039) (d:=75) p147914167 p147914317 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p90031 : Nat.Prime 90031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3001 .nil)))) (by decide +kernel)
private theorem p540187 : Nat.Prime 540187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (90031, 1)]) (.cons p2 (.cons p3 (.cons p90031 .nil))) (by decide +kernel)
private theorem p148011239 : Nat.Prime 148011239 :=
  certified_prime (a:=19) (f:=[(2, 1), (137, 1), (540187, 1)]) (.cons p2 (.cons p137 (.cons p540187 .nil))) (by decide +kernel)
private theorem p37002967 : Nat.Prime 37002967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p61 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p148011869 : Nat.Prime 148011869 :=
  certified_prime (a:=2) (f:=[(2, 2), (37002967, 1)]) (.cons p2 (.cons p37002967 .nil)) (by decide +kernel)
private theorem row3040 : Covered 3040 3041 :=
  one (certified_pair (j:=3040) (d:=315) p148011239 p148011869 (by decide +kernel))
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p148108643 : Nat.Prime 148108643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (421, 1), (15991, 1)]) (.cons p2 (.cons p11 (.cons p421 (.cons p15991 .nil)))) (by decide +kernel)
private theorem p462841 : Nat.Prime 462841 :=
  certified_prime (a:=39) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p4628411 : Nat.Prime 4628411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (462841, 1)]) (.cons p2 (.cons p5 (.cons p462841 .nil))) (by decide +kernel)
private theorem p148109153 : Nat.Prime 148109153 :=
  certified_prime (a:=3) (f:=[(2, 5), (4628411, 1)]) (.cons p2 (.cons p4628411 .nil)) (by decide +kernel)
private theorem row3041 : Covered 3041 3042 :=
  one (certified_pair (j:=3041) (d:=255) p148108643 p148109153 (by decide +kernel))
private theorem p148206067 : Nat.Prime 148206067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 2), (1277, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p1277 .nil))))) (by decide +kernel)
private theorem p26849 : Nat.Prime 26849 :=
  certified_prime (a:=3) (f:=[(2, 5), (839, 1)]) (.cons p2 (.cons p839 .nil)) (by decide +kernel)
private theorem p148206481 : Nat.Prime 148206481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (26849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p26849 .nil))))) (by decide +kernel)
private theorem row3042 : Covered 3042 3043 :=
  one (certified_pair (j:=3042) (d:=207) p148206067 p148206481 (by decide +kernel))
private theorem p148303577 : Nat.Prime 148303577 :=
  certified_prime (a:=3) (f:=[(2, 3), (1907, 1), (9721, 1)]) (.cons p2 (.cons p1907 (.cons p9721 .nil))) (by decide +kernel)
private theorem p1090469 : Nat.Prime 1090469 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (1523, 1)]) (.cons p2 (.cons p179 (.cons p1523 .nil))) (by decide +kernel)
private theorem p74151893 : Nat.Prime 74151893 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (1090469, 1)]) (.cons p2 (.cons p17 (.cons p1090469 .nil))) (by decide +kernel)
private theorem p148303787 : Nat.Prime 148303787 :=
  certified_prime (a:=2) (f:=[(2, 1), (74151893, 1)]) (.cons p2 (.cons p74151893 .nil)) (by decide +kernel)
private theorem row3043 : Covered 3043 3044 :=
  one (certified_pair (j:=3043) (d:=105) p148303577 p148303787 (by decide +kernel))
private theorem p1952641 : Nat.Prime 1952641 :=
  certified_prime (a:=31) (f:=[(2, 7), (3, 3), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p148400717 : Nat.Prime 148400717 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1952641, 1)]) (.cons p2 (.cons p19 (.cons p1952641 .nil))) (by decide +kernel)
private theorem p148401527 : Nat.Prime 148401527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (29, 1), (31, 1), (907, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p31 (.cons p907 .nil)))))) (by decide +kernel)
private theorem row3044 : Covered 3044 3045 :=
  one (certified_pair (j:=3044) (d:=405) p148400717 p148401527 (by decide +kernel))
private theorem p634609 : Nat.Prime 634609 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p113 .nil)))) (by decide +kernel)
private theorem p148498507 : Nat.Prime 148498507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (634609, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p634609 .nil)))) (by decide +kernel)
private theorem p148498681 : Nat.Prime 148498681 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (19, 1), (31, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p31 (.cons p191 .nil))))))) (by decide +kernel)
private theorem row3045 : Covered 3045 3046 :=
  one (certified_pair (j:=3045) (d:=87) p148498507 p148498681 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p4643621 : Nat.Prime 4643621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (2939, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p2939 .nil)))) (by decide +kernel)
private theorem p148595873 : Nat.Prime 148595873 :=
  certified_prime (a:=3) (f:=[(2, 5), (4643621, 1)]) (.cons p2 (.cons p4643621 .nil)) (by decide +kernel)
private theorem p1516289 : Nat.Prime 1516289 :=
  certified_prime (a:=3) (f:=[(2, 8), (5923, 1)]) (.cons p2 (.cons p5923 .nil)) (by decide +kernel)
private theorem p148596323 : Nat.Prime 148596323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1516289, 1)]) (.cons p2 (.cons p7 (.cons p1516289 .nil))) (by decide +kernel)
private theorem row3046 : Covered 3046 3047 :=
  one (certified_pair (j:=3046) (d:=225) p148595873 p148596323 (by decide +kernel))
private theorem p75479 : Nat.Prime 75479 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (2903, 1)]) (.cons p2 (.cons p13 (.cons p2903 .nil))) (by decide +kernel)
private theorem p148693631 : Nat.Prime 148693631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (197, 1), (75479, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p75479 .nil)))) (by decide +kernel)
private theorem p148693637 : Nat.Prime 148693637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 2), (67, 2)]) (.cons p2 (.cons p7 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem row3047 : Covered 3047 3048 :=
  one (certified_pair (j:=3047) (d:=3) p148693631 p148693637 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p148791187 : Nat.Prime 148791187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (281, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p281 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p442831 : Nat.Prime 442831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p509 .nil))))) (by decide +kernel)
private theorem p148791217 : Nat.Prime 148791217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (442831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p442831 .nil)))) (by decide +kernel)
private theorem row3048 : Covered 3048 3049 :=
  one (certified_pair (j:=3048) (d:=15) p148791187 p148791217 (by decide +kernel))
private theorem p148888763 : Nat.Prime 148888763 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (47, 1), (311, 1), (463, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p311 (.cons p463 .nil))))) (by decide +kernel)
private theorem p3722221 : Nat.Prime 3722221 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 3), (5, 1), (61, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p113 .nil))))) (by decide +kernel)
private theorem p148888841 : Nat.Prime 148888841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (3722221, 1)]) (.cons p2 (.cons p5 (.cons p3722221 .nil))) (by decide +kernel)
private theorem row3049 : Covered 3049 3050 :=
  one (certified_pair (j:=3049) (d:=39) p148888763 p148888841 (by decide +kernel))
private theorem p117497 : Nat.Prime 117497 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (773, 1)]) (.cons p2 (.cons p19 (.cons p773 .nil))) (by decide +kernel)
private theorem p148986197 : Nat.Prime 148986197 :=
  certified_prime (a:=2) (f:=[(2, 2), (317, 1), (117497, 1)]) (.cons p2 (.cons p317 (.cons p117497 .nil))) (by decide +kernel)
private theorem p2128381 : Nat.Prime 2128381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p148986671 : Nat.Prime 148986671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (2128381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2128381 .nil)))) (by decide +kernel)
private theorem row3050 : Covered 3050 3051 :=
  one (certified_pair (j:=3050) (d:=237) p148986197 p148986671 (by decide +kernel))
private theorem p167887 : Nat.Prime 167887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (3109, 1)]) (.cons p2 (.cons p3 (.cons p3109 .nil))) (by decide +kernel)
private theorem p149083657 : Nat.Prime 149083657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (167887, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p167887 .nil)))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p149084539 : Nat.Prime 149084539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (127, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p127 (.cons p2017 .nil))))) (by decide +kernel)
private theorem row3051 : Covered 3051 3052 :=
  one (certified_pair (j:=3051) (d:=441) p149083657 p149084539 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p53279 : Nat.Prime 53279 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1567, 1)]) (.cons p2 (.cons p17 (.cons p1567 .nil))) (by decide +kernel)
private theorem p426233 : Nat.Prime 426233 :=
  certified_prime (a:=3) (f:=[(2, 3), (53279, 1)]) (.cons p2 (.cons p53279 .nil)) (by decide +kernel)
private theorem p149181551 : Nat.Prime 149181551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (7, 1), (426233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p426233 .nil)))) (by decide +kernel)
private theorem p105653 : Nat.Prime 105653 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (433, 1)]) (.cons p2 (.cons p61 (.cons p433 .nil))) (by decide +kernel)
private theorem p149182037 : Nat.Prime 149182037 :=
  certified_prime (a:=2) (f:=[(2, 2), (353, 1), (105653, 1)]) (.cons p2 (.cons p353 (.cons p105653 .nil))) (by decide +kernel)
private theorem row3052 : Covered 3052 3053 :=
  one (certified_pair (j:=3052) (d:=243) p149181551 p149182037 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p621997 : Nat.Prime 621997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (3049, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3049 .nil)))) (by decide +kernel)
private theorem p3731983 : Nat.Prime 3731983 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (621997, 1)]) (.cons p2 (.cons p3 (.cons p621997 .nil))) (by decide +kernel)
private theorem p149279321 : Nat.Prime 149279321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3731983, 1)]) (.cons p2 (.cons p5 (.cons p3731983 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p115363 : Nat.Prime 115363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p149279723 : Nat.Prime 149279723 :=
  certified_prime (a:=2) (f:=[(2, 1), (647, 1), (115363, 1)]) (.cons p2 (.cons p647 (.cons p115363 .nil))) (by decide +kernel)
private theorem row3053 : Covered 3053 3054 :=
  one (certified_pair (j:=3053) (d:=201) p149279321 p149279723 (by decide +kernel))
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p149376541 : Nat.Prime 149376541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (937, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p937 (.cons p2657 .nil))))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p7517 : Nat.Prime 7517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1879, 1)]) (.cons p2 (.cons p1879 .nil)) (by decide +kernel)
private theorem p1037347 : Nat.Prime 1037347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (7517, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p7517 .nil)))) (by decide +kernel)
private theorem p4149389 : Nat.Prime 4149389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1037347, 1)]) (.cons p2 (.cons p1037347 .nil)) (by decide +kernel)
private theorem p8298779 : Nat.Prime 8298779 :=
  certified_prime (a:=2) (f:=[(2, 1), (4149389, 1)]) (.cons p2 (.cons p4149389 .nil)) (by decide +kernel)
private theorem p149378023 : Nat.Prime 149378023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (8298779, 1)]) (.cons p2 (.cons p3 (.cons p8298779 .nil))) (by decide +kernel)
private theorem row3054 : Covered 3054 3055 :=
  one (certified_pair (j:=3054) (d:=741) p149376541 p149378023 (by decide +kernel))
private theorem p121327 : Nat.Prime 121327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p277 .nil)))) (by decide +kernel)
private theorem p3397157 : Nat.Prime 3397157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (121327, 1)]) (.cons p2 (.cons p7 (.cons p121327 .nil))) (by decide +kernel)
private theorem p149474909 : Nat.Prime 149474909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (3397157, 1)]) (.cons p2 (.cons p11 (.cons p3397157 .nil))) (by decide +kernel)
private theorem p149475239 : Nat.Prime 149475239 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (73, 1), (163, 1), (571, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p163 (.cons p571 .nil))))) (by decide +kernel)
private theorem row3055 : Covered 3055 3056 :=
  one (certified_pair (j:=3055) (d:=165) p149474909 p149475239 (by decide +kernel))
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1)]) (.cons p2 (.cons p5711 .nil)) (by decide +kernel)
private theorem p149572763 : Nat.Prime 149572763 :=
  certified_prime (a:=2) (f:=[(2, 1), (6547, 1), (11423, 1)]) (.cons p2 (.cons p6547 (.cons p11423 .nil))) (by decide +kernel)
private theorem p15439 : Nat.Prime 15439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p149573033 : Nat.Prime 149573033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1), (15439, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p15439 .nil)))) (by decide +kernel)
private theorem row3056 : Covered 3056 3057 :=
  one (certified_pair (j:=3056) (d:=135) p149572763 p149573033 (by decide +kernel))
private theorem p149670751 : Nat.Prime 149670751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (197, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p149670757 : Nat.Prime 149670757 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (2039, 2)]) (.cons p2 (.cons p3 (.cons p2039 .nil))) (by decide +kernel)
private theorem row3057 : Covered 3057 3058 :=
  one (certified_pair (j:=3057) (d:=3) p149670751 p149670757 (by decide +kernel))
private theorem p668609 : Nat.Prime 668609 :=
  certified_prime (a:=3) (f:=[(2, 6), (31, 1), (337, 1)]) (.cons p2 (.cons p31 (.cons p337 .nil))) (by decide +kernel)
private theorem p149768417 : Nat.Prime 149768417 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (668609, 1)]) (.cons p2 (.cons p7 (.cons p668609 .nil))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p17093 : Nat.Prime 17093 :=
  certified_prime (a:=2) (f:=[(2, 2), (4273, 1)]) (.cons p2 (.cons p4273 .nil)) (by decide +kernel)
private theorem p149768867 : Nat.Prime 149768867 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (337, 1), (17093, 1)]) (.cons p2 (.cons p13 (.cons p337 (.cons p17093 .nil)))) (by decide +kernel)
private theorem row3058 : Covered 3058 3059 :=
  one (certified_pair (j:=3058) (d:=225) p149768417 p149768867 (by decide +kernel))
private theorem p149866553 : Nat.Prime 149866553 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 2), (181, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p181 .nil)))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p149866571 : Nat.Prime 149866571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (293, 1), (7307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p293 (.cons p7307 .nil))))) (by decide +kernel)
private theorem row3059 : Covered 3059 3060 :=
  one (certified_pair (j:=3059) (d:=9) p149866553 p149866571 (by decide +kernel))
private theorem p35911 : Nat.Prime 35911 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p149964337 : Nat.Prime 149964337 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (29, 1), (35911, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p35911 .nil)))) (by decide +kernel)
private theorem p4998823 : Nat.Prime 4998823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1), (3457, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p3457 .nil)))) (by decide +kernel)
private theorem p149964691 : Nat.Prime 149964691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (4998823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4998823 .nil)))) (by decide +kernel)
private theorem row3060 : Covered 3060 3061 :=
  one (certified_pair (j:=3060) (d:=177) p149964337 p149964691 (by decide +kernel))
private theorem p11047 : Nat.Prime 11047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p37515613 : Nat.Prime 37515613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (283, 1), (11047, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p11047 .nil)))) (by decide +kernel)
private theorem p150062453 : Nat.Prime 150062453 :=
  certified_prime (a:=2) (f:=[(2, 2), (37515613, 1)]) (.cons p2 (.cons p37515613 .nil)) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p261433 : Nat.Prime 261433 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p150062543 : Nat.Prime 150062543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (261433, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p261433 .nil)))) (by decide +kernel)
private theorem row3061 : Covered 3061 3062 :=
  one (certified_pair (j:=3061) (d:=45) p150062453 p150062543 (by decide +kernel))
private theorem p43753 : Nat.Prime 43753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p2887699 : Nat.Prime 2887699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (43753, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43753 .nil)))) (by decide +kernel)
private theorem p150160349 : Nat.Prime 150160349 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2887699, 1)]) (.cons p2 (.cons p13 (.cons p2887699 .nil))) (by decide +kernel)
private theorem p133121 : Nat.Prime 133121 :=
  certified_prime (a:=3) (f:=[(2, 11), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p798727 : Nat.Prime 798727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (133121, 1)]) (.cons p2 (.cons p3 (.cons p133121 .nil))) (by decide +kernel)
private theorem p75080339 : Nat.Prime 75080339 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (798727, 1)]) (.cons p2 (.cons p47 (.cons p798727 .nil))) (by decide +kernel)
private theorem p150160679 : Nat.Prime 150160679 :=
  certified_prime (a:=7) (f:=[(2, 1), (75080339, 1)]) (.cons p2 (.cons p75080339 .nil)) (by decide +kernel)
private theorem row3062 : Covered 3062 3063 :=
  one (certified_pair (j:=3062) (d:=165) p150160349 p150160679 (by decide +kernel))
private theorem p22541 : Nat.Prime 22541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p150258307 : Nat.Prime 150258307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (101, 1), (22541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p101 (.cons p22541 .nil))))) (by decide +kernel)
private theorem p150258817 : Nat.Prime 150258817 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 2), (23, 1), (53, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p107 .nil))))) (by decide +kernel)
private theorem row3063 : Covered 3063 3064 :=
  one (certified_pair (j:=3063) (d:=255) p150258307 p150258817 (by decide +kernel))
private theorem p10831 : Nat.Prime 10831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p150355943 : Nat.Prime 150355943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (631, 1), (10831, 1)]) (.cons p2 (.cons p11 (.cons p631 (.cons p10831 .nil)))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p150357341 : Nat.Prime 150357341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (103, 1), (10427, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 (.cons p10427 .nil))))) (by decide +kernel)
private theorem row3064 : Covered 3064 3065 :=
  one (certified_pair (j:=3064) (d:=699) p150355943 p150357341 (by decide +kernel))
private theorem p18806831 : Nat.Prime 18806831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (173, 1), (1553, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173 (.cons p1553 .nil))))) (by decide +kernel)
private theorem p150454649 : Nat.Prime 150454649 :=
  certified_prime (a:=3) (f:=[(2, 3), (18806831, 1)]) (.cons p2 (.cons p18806831 .nil)) (by decide +kernel)
private theorem p157051 : Nat.Prime 157051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 .nil)))) (by decide +kernel)
private theorem p150454859 : Nat.Prime 150454859 :=
  certified_prime (a:=2) (f:=[(2, 1), (479, 1), (157051, 1)]) (.cons p2 (.cons p479 (.cons p157051 .nil))) (by decide +kernel)
private theorem row3065 : Covered 3065 3066 :=
  one (certified_pair (j:=3065) (d:=105) p150454649 p150454859 (by decide +kernel))
private theorem p150552739 : Nat.Prime 150552739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (151, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p151 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p150553057 : Nat.Prime 150553057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (281, 1), (5581, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p5581 .nil)))) (by decide +kernel)
private theorem row3066 : Covered 3066 3067 :=
  one (certified_pair (j:=3066) (d:=159) p150552739 p150553057 (by decide +kernel))
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p150650909 : Nat.Prime 150650909 :=
  certified_prime (a:=2) (f:=[(2, 2), (5483, 1), (6869, 1)]) (.cons p2 (.cons p5483 (.cons p6869 .nil))) (by decide +kernel)
private theorem p130547 : Nat.Prime 130547 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (5021, 1)]) (.cons p2 (.cons p13 (.cons p5021 .nil))) (by decide +kernel)
private theorem p150651239 : Nat.Prime 150651239 :=
  certified_prime (a:=7) (f:=[(2, 1), (577, 1), (130547, 1)]) (.cons p2 (.cons p577 (.cons p130547 .nil))) (by decide +kernel)
private theorem row3067 : Covered 3067 3068 :=
  one (certified_pair (j:=3067) (d:=165) p150650909 p150651239 (by decide +kernel))
private theorem p2431433 : Nat.Prime 2431433 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1), (619, 1)]) (.cons p2 (.cons p491 (.cons p619 .nil))) (by decide +kernel)
private theorem p150748847 : Nat.Prime 150748847 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (2431433, 1)]) (.cons p2 (.cons p31 (.cons p2431433 .nil))) (by decide +kernel)
private theorem p150749717 : Nat.Prime 150749717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1459, 1), (1987, 1)]) (.cons p2 (.cons p13 (.cons p1459 (.cons p1987 .nil)))) (by decide +kernel)
private theorem row3068 : Covered 3068 3069 :=
  one (certified_pair (j:=3068) (d:=435) p150748847 p150749717 (by decide +kernel))
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p150847453 : Nat.Prime 150847453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (71, 1), (8431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p8431 .nil))))) (by decide +kernel)
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p150847591 : Nat.Prime 150847591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (569, 1), (8837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p569 (.cons p8837 .nil))))) (by decide +kernel)
private theorem row3069 : Covered 3069 3070 :=
  one (certified_pair (j:=3069) (d:=69) p150847453 p150847591 (by decide +kernel))
private theorem p39227 : Nat.Prime 39227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1783, 1)]) (.cons p2 (.cons p11 (.cons p1783 .nil))) (by decide +kernel)
private theorem p150945497 : Nat.Prime 150945497 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (37, 1), (39227, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p39227 .nil)))) (by decide +kernel)
private theorem p191071 : Nat.Prime 191071 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p193 .nil))))) (by decide +kernel)
private theorem p150946091 : Nat.Prime 150946091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (191071, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p191071 .nil)))) (by decide +kernel)
private theorem row3070 : Covered 3070 3071 :=
  one (certified_pair (j:=3070) (d:=297) p150945497 p150946091 (by decide +kernel))
private theorem p151043069 : Nat.Prime 151043069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (83, 1), (701, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p83 (.cons p701 .nil))))) (by decide +kernel)
private theorem p712477 : Nat.Prime 712477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (733, 1)]) (.cons p2 (.cons p3 (.cons p733 .nil))) (by decide +kernel)
private theorem p75522563 : Nat.Prime 75522563 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (712477, 1)]) (.cons p2 (.cons p53 (.cons p712477 .nil))) (by decide +kernel)
private theorem p151045127 : Nat.Prime 151045127 :=
  certified_prime (a:=5) (f:=[(2, 1), (75522563, 1)]) (.cons p2 (.cons p75522563 .nil)) (by decide +kernel)
private theorem row3071 : Covered 3071 3072 :=
  one (certified_pair (j:=3071) (d:=1029) p151043069 p151045127 (by decide +kernel))

theorem block2560 : Covered 2560 3072 :=
  (join (join (join (join (join (join (join (join (join row2560 row2561) (join row2562 row2563)) (join (join row2564 row2565) (join row2566 row2567))) (join (join (join row2568 row2569) (join row2570 row2571)) (join (join row2572 row2573) (join row2574 row2575)))) (join (join (join (join row2576 row2577) (join row2578 row2579)) (join (join row2580 row2581) (join row2582 row2583))) (join (join (join row2584 row2585) (join row2586 row2587)) (join (join row2588 row2589) (join row2590 row2591))))) (join (join (join (join (join row2592 row2593) (join row2594 row2595)) (join (join row2596 row2597) (join row2598 row2599))) (join (join (join row2600 row2601) (join row2602 row2603)) (join (join row2604 row2605) (join row2606 row2607)))) (join (join (join (join row2608 row2609) (join row2610 row2611)) (join (join row2612 row2613) (join row2614 row2615))) (join (join (join row2616 row2617) (join row2618 row2619)) (join (join row2620 row2621) (join row2622 row2623)))))) (join (join (join (join (join (join row2624 row2625) (join row2626 row2627)) (join (join row2628 row2629) (join row2630 row2631))) (join (join (join row2632 row2633) (join row2634 row2635)) (join (join row2636 row2637) (join row2638 row2639)))) (join (join (join (join row2640 row2641) (join row2642 row2643)) (join (join row2644 row2645) (join row2646 row2647))) (join (join (join row2648 row2649) (join row2650 row2651)) (join (join row2652 row2653) (join row2654 row2655))))) (join (join (join (join (join row2656 row2657) (join row2658 row2659)) (join (join row2660 row2661) (join row2662 row2663))) (join (join (join row2664 row2665) (join row2666 row2667)) (join (join row2668 row2669) (join row2670 row2671)))) (join (join (join (join row2672 row2673) (join row2674 row2675)) (join (join row2676 row2677) (join row2678 row2679))) (join (join (join row2680 row2681) (join row2682 row2683)) (join (join row2684 row2685) (join row2686 row2687))))))) (join (join (join (join (join (join (join row2688 row2689) (join row2690 row2691)) (join (join row2692 row2693) (join row2694 row2695))) (join (join (join row2696 row2697) (join row2698 row2699)) (join (join row2700 row2701) (join row2702 row2703)))) (join (join (join (join row2704 row2705) (join row2706 row2707)) (join (join row2708 row2709) (join row2710 row2711))) (join (join (join row2712 row2713) (join row2714 row2715)) (join (join row2716 row2717) (join row2718 row2719))))) (join (join (join (join (join row2720 row2721) (join row2722 row2723)) (join (join row2724 row2725) (join row2726 row2727))) (join (join (join row2728 row2729) (join row2730 row2731)) (join (join row2732 row2733) (join row2734 row2735)))) (join (join (join (join row2736 row2737) (join row2738 row2739)) (join (join row2740 row2741) (join row2742 row2743))) (join (join (join row2744 row2745) (join row2746 row2747)) (join (join row2748 row2749) (join row2750 row2751)))))) (join (join (join (join (join (join row2752 row2753) (join row2754 row2755)) (join (join row2756 row2757) (join row2758 row2759))) (join (join (join row2760 row2761) (join row2762 row2763)) (join (join row2764 row2765) (join row2766 row2767)))) (join (join (join (join row2768 row2769) (join row2770 row2771)) (join (join row2772 row2773) (join row2774 row2775))) (join (join (join row2776 row2777) (join row2778 row2779)) (join (join row2780 row2781) (join row2782 row2783))))) (join (join (join (join (join row2784 row2785) (join row2786 row2787)) (join (join row2788 row2789) (join row2790 row2791))) (join (join (join row2792 row2793) (join row2794 row2795)) (join (join row2796 row2797) (join row2798 row2799)))) (join (join (join (join row2800 row2801) (join row2802 row2803)) (join (join row2804 row2805) (join row2806 row2807))) (join (join (join row2808 row2809) (join row2810 row2811)) (join (join row2812 row2813) (join row2814 row2815)))))))) (join (join (join (join (join (join (join (join row2816 row2817) (join row2818 row2819)) (join (join row2820 row2821) (join row2822 row2823))) (join (join (join row2824 row2825) (join row2826 row2827)) (join (join row2828 row2829) (join row2830 row2831)))) (join (join (join (join row2832 row2833) (join row2834 row2835)) (join (join row2836 row2837) (join row2838 row2839))) (join (join (join row2840 row2841) (join row2842 row2843)) (join (join row2844 row2845) (join row2846 row2847))))) (join (join (join (join (join row2848 row2849) (join row2850 row2851)) (join (join row2852 row2853) (join row2854 row2855))) (join (join (join row2856 row2857) (join row2858 row2859)) (join (join row2860 row2861) (join row2862 row2863)))) (join (join (join (join row2864 row2865) (join row2866 row2867)) (join (join row2868 row2869) (join row2870 row2871))) (join (join (join row2872 row2873) (join row2874 row2875)) (join (join row2876 row2877) (join row2878 row2879)))))) (join (join (join (join (join (join row2880 row2881) (join row2882 row2883)) (join (join row2884 row2885) (join row2886 row2887))) (join (join (join row2888 row2889) (join row2890 row2891)) (join (join row2892 row2893) (join row2894 row2895)))) (join (join (join (join row2896 row2897) (join row2898 row2899)) (join (join row2900 row2901) (join row2902 row2903))) (join (join (join row2904 row2905) (join row2906 row2907)) (join (join row2908 row2909) (join row2910 row2911))))) (join (join (join (join (join row2912 row2913) (join row2914 row2915)) (join (join row2916 row2917) (join row2918 row2919))) (join (join (join row2920 row2921) (join row2922 row2923)) (join (join row2924 row2925) (join row2926 row2927)))) (join (join (join (join row2928 row2929) (join row2930 row2931)) (join (join row2932 row2933) (join row2934 row2935))) (join (join (join row2936 row2937) (join row2938 row2939)) (join (join row2940 row2941) (join row2942 row2943))))))) (join (join (join (join (join (join (join row2944 row2945) (join row2946 row2947)) (join (join row2948 row2949) (join row2950 row2951))) (join (join (join row2952 row2953) (join row2954 row2955)) (join (join row2956 row2957) (join row2958 row2959)))) (join (join (join (join row2960 row2961) (join row2962 row2963)) (join (join row2964 row2965) (join row2966 row2967))) (join (join (join row2968 row2969) (join row2970 row2971)) (join (join row2972 row2973) (join row2974 row2975))))) (join (join (join (join (join row2976 row2977) (join row2978 row2979)) (join (join row2980 row2981) (join row2982 row2983))) (join (join (join row2984 row2985) (join row2986 row2987)) (join (join row2988 row2989) (join row2990 row2991)))) (join (join (join (join row2992 row2993) (join row2994 row2995)) (join (join row2996 row2997) (join row2998 row2999))) (join (join (join row3000 row3001) (join row3002 row3003)) (join (join row3004 row3005) (join row3006 row3007)))))) (join (join (join (join (join (join row3008 row3009) (join row3010 row3011)) (join (join row3012 row3013) (join row3014 row3015))) (join (join (join row3016 row3017) (join row3018 row3019)) (join (join row3020 row3021) (join row3022 row3023)))) (join (join (join (join row3024 row3025) (join row3026 row3027)) (join (join row3028 row3029) (join row3030 row3031))) (join (join (join row3032 row3033) (join row3034 row3035)) (join (join row3036 row3037) (join row3038 row3039))))) (join (join (join (join (join row3040 row3041) (join row3042 row3043)) (join (join row3044 row3045) (join row3046 row3047))) (join (join (join row3048 row3049) (join row3050 row3051)) (join (join row3052 row3053) (join row3054 row3055)))) (join (join (join (join row3056 row3057) (join row3058 row3059)) (join (join row3060 row3061) (join row3062 row3063))) (join (join (join row3064 row3065) (join row3066 row3067)) (join (join row3068 row3069) (join row3070 row3071)))))))))

end Erdos470PrimePairs.Finite
