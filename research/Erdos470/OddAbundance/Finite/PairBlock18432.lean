module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5436702679 : Nat.Prime 5436702679 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (541, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p541 (.cons p3541 .nil)))))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p409267 : Nat.Prime 409267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p5436702829 : Nat.Prime 5436702829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (41, 1), (409267, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p409267 .nil)))) (by decide +kernel)
private theorem row18432 : Covered 18432 18433 :=
  one (certified_pair (j:=18432) (d:=75) p5436702679 p5436702829 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p18439 : Nat.Prime 18439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p5437292321 : Nat.Prime 5437292321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (19, 1), (97, 1), (18439, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p97 (.cons p18439 .nil))))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p15139 : Nat.Prime 15139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p179579 : Nat.Prime 179579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5437292963 : Nat.Prime 5437292963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (15139, 1), (179579, 1)]) (.cons p2 (.cons p15139 (.cons p179579 .nil))) (by decide +kernel)
private theorem row18433 : Covered 18433 18434 :=
  one (certified_pair (j:=18433) (d:=321) p5437292321 p5437292963 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5437882367 : Nat.Prime 5437882367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (79, 1), (151, 1), (32561, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p151 (.cons p32561 .nil))))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p5437882757 : Nat.Prime 5437882757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (199, 1), (1021, 1), (6691, 1)]) (.cons p2 (.cons p199 (.cons p1021 (.cons p6691 .nil)))) (by decide +kernel)
private theorem row18434 : Covered 18434 18435 :=
  one (certified_pair (j:=18434) (d:=195) p5437882367 p5437882757 (by decide +kernel))
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p36256483 : Nat.Prime 36256483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (43, 1), (139, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p139 (.cons p337 .nil))))) (by decide +kernel)
private theorem p5438472451 : Nat.Prime 5438472451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (36256483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36256483 .nil)))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p14162689 : Nat.Prime 14162689 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 4), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p5438472577 : Nat.Prime 5438472577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 1), (14162689, 1)]) (.cons p2 (.cons p3 (.cons p14162689 .nil))) (by decide +kernel)
private theorem row18435 : Covered 18435 18436 :=
  one (certified_pair (j:=18435) (d:=63) p5438472451 p5438472577 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p18797 : Nat.Prime 18797 :=
  certified_prime (a:=3) (f:=[(2, 2), (37, 1), (127, 1)]) (.cons p2 (.cons p37 (.cons p127 .nil))) (by decide +kernel)
private theorem p5439062327 : Nat.Prime 5439062327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (149, 1), (971, 1), (18797, 1)]) (.cons p2 (.cons p149 (.cons p971 (.cons p18797 .nil)))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p23473 : Nat.Prime 23473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p93893 : Nat.Prime 93893 :=
  certified_prime (a:=2) (f:=[(2, 2), (23473, 1)]) (.cons p2 (.cons p23473 .nil)) (by decide +kernel)
private theorem p187787 : Nat.Prime 187787 :=
  certified_prime (a:=2) (f:=[(2, 1), (93893, 1)]) (.cons p2 (.cons p93893 .nil)) (by decide +kernel)
private theorem p5439062669 : Nat.Prime 5439062669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (557, 1), (187787, 1)]) (.cons p2 (.cons p13 (.cons p557 (.cons p187787 .nil)))) (by decide +kernel)
private theorem row18436 : Covered 18436 18437 :=
  one (certified_pair (j:=18436) (d:=171) p5439062327 p5439062669 (by decide +kernel))
private theorem p6181423 : Nat.Prime 6181423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p43 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p5439652241 : Nat.Prime 5439652241 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 4), (5, 1), (11, 1), (6181423, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6181423 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p411347 : Nat.Prime 411347 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (1217, 1)]) (.cons p2 (.cons p13 (.cons p1217 .nil))) (by decide +kernel)
private theorem p93787117 : Nat.Prime 93787117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (411347, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p411347 .nil)))) (by decide +kernel)
private theorem p5439652787 : Nat.Prime 5439652787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (93787117, 1)]) (.cons p2 (.cons p29 (.cons p93787117 .nil))) (by decide +kernel)
private theorem row18437 : Covered 18437 18438 :=
  one (certified_pair (j:=18437) (d:=273) p5439652241 p5439652787 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p15269 : Nat.Prime 15269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p347 .nil))) (by decide +kernel)
private theorem p274843 : Nat.Prime 274843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (15269, 1)]) (.cons p2 (.cons p3 (.cons p15269 .nil))) (by decide +kernel)
private theorem p5440242343 : Nat.Prime 5440242343 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (3299, 1), (274843, 1)]) (.cons p2 (.cons p3 (.cons p3299 (.cons p274843 .nil)))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p5440242781 : Nat.Prime 5440242781 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (727, 1), (5939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p727 (.cons p5939 .nil)))))) (by decide +kernel)
private theorem row18438 : Covered 18438 18439 :=
  one (certified_pair (j:=18438) (d:=219) p5440242343 p5440242781 (by decide +kernel))
private theorem p9445889 : Nat.Prime 9445889 :=
  certified_prime (a:=3) (f:=[(2, 9), (19, 1), (971, 1)]) (.cons p2 (.cons p19 (.cons p971 .nil))) (by decide +kernel)
private theorem p18891779 : Nat.Prime 18891779 :=
  certified_prime (a:=2) (f:=[(2, 1), (9445889, 1)]) (.cons p2 (.cons p9445889 .nil)) (by decide +kernel)
private theorem p1360208089 : Nat.Prime 1360208089 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (18891779, 1)]) (.cons p2 (.cons p3 (.cons p18891779 .nil))) (by decide +kernel)
private theorem p5440832357 : Nat.Prime 5440832357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1360208089, 1)]) (.cons p2 (.cons p1360208089 .nil)) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p6659 : Nat.Prime 6659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p1451663 : Nat.Prime 1451663 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (6659, 1)]) (.cons p2 (.cons p109 (.cons p6659 .nil))) (by decide +kernel)
private theorem p2720416463 : Nat.Prime 2720416463 :=
  certified_prime (a:=5) (f:=[(2, 1), (937, 1), (1451663, 1)]) (.cons p2 (.cons p937 (.cons p1451663 .nil))) (by decide +kernel)
private theorem p5440832927 : Nat.Prime 5440832927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2720416463, 1)]) (.cons p2 (.cons p2720416463 .nil)) (by decide +kernel)
private theorem row18439 : Covered 18439 18440 :=
  one (certified_pair (j:=18439) (d:=285) p5440832357 p5440832927 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p27207113 : Nat.Prime 27207113 :=
  certified_prime (a:=3) (f:=[(2, 3), (1789, 1), (1901, 1)]) (.cons p2 (.cons p1789 (.cons p1901 .nil))) (by decide +kernel)
private theorem p5441422601 : Nat.Prime 5441422601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (27207113, 1)]) (.cons p2 (.cons p5 (.cons p27207113 .nil))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p680177863 : Nat.Prime 680177863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (83, 1), (5003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p83 (.cons p5003 .nil)))))) (by decide +kernel)
private theorem p2720711453 : Nat.Prime 2720711453 :=
  certified_prime (a:=2) (f:=[(2, 2), (680177863, 1)]) (.cons p2 (.cons p680177863 .nil)) (by decide +kernel)
private theorem p5441422907 : Nat.Prime 5441422907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2720711453, 1)]) (.cons p2 (.cons p2720711453 .nil)) (by decide +kernel)
private theorem row18440 : Covered 18440 18441 :=
  one (certified_pair (j:=18440) (d:=153) p5441422601 p5441422907 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p453501071 : Nat.Prime 453501071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (349, 1), (11813, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p349 (.cons p11813 .nil))))) (by decide +kernel)
private theorem p907002143 : Nat.Prime 907002143 :=
  certified_prime (a:=5) (f:=[(2, 1), (453501071, 1)]) (.cons p2 (.cons p453501071 .nil)) (by decide +kernel)
private theorem p5442012859 : Nat.Prime 5442012859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (907002143, 1)]) (.cons p2 (.cons p3 (.cons p907002143 .nil))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p5442012937 : Nat.Prime 5442012937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (613, 1), (7253, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p613 (.cons p7253 .nil))))) (by decide +kernel)
private theorem row18441 : Covered 18441 18442 :=
  one (certified_pair (j:=18441) (d:=39) p5442012859 p5442012937 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p5442601919 : Nat.Prime 5442601919 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (13, 1), (17, 1), (23, 1), (191, 1), (2803, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p23 (.cons p191 (.cons p2803 .nil)))))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p28346897 : Nat.Prime 28346897 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (67, 1), (853, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p853 .nil)))) (by decide +kernel)
private theorem p1360651057 : Nat.Prime 1360651057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (28346897, 1)]) (.cons p2 (.cons p3 (.cons p28346897 .nil))) (by decide +kernel)
private theorem p5442604229 : Nat.Prime 5442604229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1360651057, 1)]) (.cons p2 (.cons p1360651057 .nil)) (by decide +kernel)
private theorem row18442 : Covered 18442 18443 :=
  one (certified_pair (j:=18442) (d:=1155) p5442601919 p5442604229 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p1436957 : Nat.Prime 1436957 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (2411, 1)]) (.cons p2 (.cons p149 (.cons p2411 .nil))) (by decide +kernel)
private theorem p5443193117 : Nat.Prime 5443193117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (947, 1), (1436957, 1)]) (.cons p2 (.cons p947 (.cons p1436957 .nil))) (by decide +kernel)
private theorem p12923 : Nat.Prime 12923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p210601 : Nat.Prime 210601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5443193447 : Nat.Prime 5443193447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (12923, 1), (210601, 1)]) (.cons p2 (.cons p12923 (.cons p210601 .nil))) (by decide +kernel)
private theorem row18443 : Covered 18443 18444 :=
  one (certified_pair (j:=18443) (d:=165) p5443193117 p5443193447 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p5443783381 : Nat.Prime 5443783381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2), (251, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p251 (.cons p2459 .nil)))))) (by decide +kernel)
private theorem p31286113 : Nat.Prime 31286113 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (13, 1), (43, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p43 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p5443783663 : Nat.Prime 5443783663 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (31286113, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31286113 .nil)))) (by decide +kernel)
private theorem row18444 : Covered 18444 18445 :=
  one (certified_pair (j:=18444) (d:=141) p5443783381 p5443783663 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p804191 : Nat.Prime 804191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (137, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p587 .nil)))) (by decide +kernel)
private theorem p5444373071 : Nat.Prime 5444373071 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (677, 1), (804191, 1)]) (.cons p2 (.cons p5 (.cons p677 (.cons p804191 .nil)))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3968203 : Nat.Prime 3968203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (107, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p883 .nil))))) (by decide +kernel)
private theorem p5444374517 : Nat.Prime 5444374517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 3), (3968203, 1)]) (.cons p2 (.cons p7 (.cons p3968203 .nil))) (by decide +kernel)
private theorem row18445 : Covered 18445 18446 :=
  one (certified_pair (j:=18445) (d:=723) p5444373071 p5444374517 (by decide +kernel))
private theorem p2215201 : Nat.Prime 2215201 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 2), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p5444964059 : Nat.Prime 5444964059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1229, 1), (2215201, 1)]) (.cons p2 (.cons p1229 (.cons p2215201 .nil))) (by decide +kernel)
private theorem p13669 : Nat.Prime 13669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5444964137 : Nat.Prime 5444964137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (29, 1), (101, 1), (13669, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p101 (.cons p13669 .nil))))) (by decide +kernel)
private theorem row18446 : Covered 18446 18447 :=
  one (certified_pair (j:=18446) (d:=39) p5444964059 p5444964137 (by decide +kernel))
private theorem p129656039 : Nat.Prime 129656039 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 2), (179579, 1)]) (.cons p2 (.cons p19 (.cons p179579 .nil))) (by decide +kernel)
private theorem p5445553639 : Nat.Prime 5445553639 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (129656039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p129656039 .nil)))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p151265423 : Nat.Prime 151265423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (19, 1), (3041, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p19 (.cons p3041 .nil)))))) (by decide +kernel)
private theorem p5445555229 : Nat.Prime 5445555229 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (151265423, 1)]) (.cons p2 (.cons p3 (.cons p151265423 .nil))) (by decide +kernel)
private theorem row18447 : Covered 18447 18448 :=
  one (certified_pair (j:=18447) (d:=795) p5445553639 p5445555229 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5446144061 : Nat.Prime 5446144061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3929, 1), (9901, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3929 (.cons p9901 .nil))))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p80329 : Nat.Prime 80329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (3347, 1)]) (.cons p2 (.cons p3 (.cons p3347 .nil))) (by decide +kernel)
private theorem p5446145543 : Nat.Prime 5446145543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (109, 1), (311, 1), (80329, 1)]) (.cons p2 (.cons p109 (.cons p311 (.cons p80329 .nil)))) (by decide +kernel)
private theorem row18448 : Covered 18448 18449 :=
  one (certified_pair (j:=18448) (d:=741) p5446144061 p5446145543 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p22907 : Nat.Prime 22907 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (881, 1)]) (.cons p2 (.cons p13 (.cons p881 .nil))) (by decide +kernel)
private theorem p5446734833 : Nat.Prime 5446734833 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (7, 1), (11, 1), (193, 1), (22907, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p193 (.cons p22907 .nil))))) (by decide +kernel)
private theorem p232171 : Nat.Prime 232171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (71, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p109 .nil))))) (by decide +kernel)
private theorem p1393027 : Nat.Prime 1393027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (232171, 1)]) (.cons p2 (.cons p3 (.cons p232171 .nil))) (by decide +kernel)
private theorem p5446735571 : Nat.Prime 5446735571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (1393027, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p1393027 .nil))))) (by decide +kernel)
private theorem row18449 : Covered 18449 18450 :=
  one (certified_pair (j:=18449) (d:=369) p5446734833 p5446735571 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p43232743 : Nat.Prime 43232743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (251, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 (.cons p1367 .nil))))) (by decide +kernel)
private theorem p5447325619 : Nat.Prime 5447325619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (43232743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43232743 .nil)))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p100519 : Nat.Prime 100519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p5447325649 : Nat.Prime 5447325649 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (1129, 1), (100519, 1)]) (.cons p2 (.cons p3 (.cons p1129 (.cons p100519 .nil)))) (by decide +kernel)
private theorem row18450 : Covered 18450 18451 :=
  one (certified_pair (j:=18450) (d:=15) p5447325619 p5447325649 (by decide +kernel))
private theorem p9591401 : Nat.Prime 9591401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (13, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p19182803 : Nat.Prime 19182803 :=
  certified_prime (a:=2) (f:=[(2, 1), (9591401, 1)]) (.cons p2 (.cons p9591401 .nil)) (by decide +kernel)
private theorem p5447916053 : Nat.Prime 5447916053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 1), (19182803, 1)]) (.cons p2 (.cons p71 (.cons p19182803 .nil))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p48869 : Nat.Prime 48869 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (643, 1)]) (.cons p2 (.cons p19 (.cons p643 .nil))) (by decide +kernel)
private theorem p272395807 : Nat.Prime 272395807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (929, 1), (48869, 1)]) (.cons p2 (.cons p3 (.cons p929 (.cons p48869 .nil)))) (by decide +kernel)
private theorem p2723958071 : Nat.Prime 2723958071 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (272395807, 1)]) (.cons p2 (.cons p5 (.cons p272395807 .nil))) (by decide +kernel)
private theorem p5447916143 : Nat.Prime 5447916143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2723958071, 1)]) (.cons p2 (.cons p2723958071 .nil)) (by decide +kernel)
private theorem row18451 : Covered 18451 18452 :=
  one (certified_pair (j:=18451) (d:=45) p5447916053 p5447916143 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p362027 : Nat.Prime 362027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (1361, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p5448506351 : Nat.Prime 5448506351 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (7, 1), (43, 1), (362027, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p362027 .nil))))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p569213 : Nat.Prime 569213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (701, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p701 .nil)))) (by decide +kernel)
private theorem p5448506837 : Nat.Prime 5448506837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2393, 1), (569213, 1)]) (.cons p2 (.cons p2393 (.cons p569213 .nil))) (by decide +kernel)
private theorem row18452 : Covered 18452 18453 :=
  one (certified_pair (j:=18452) (d:=243) p5448506351 p5448506837 (by decide +kernel))
private theorem p160343 : Nat.Prime 160343 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (881, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p881 .nil)))) (by decide +kernel)
private theorem p37840949 : Nat.Prime 37840949 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (160343, 1)]) (.cons p2 (.cons p59 (.cons p160343 .nil))) (by decide +kernel)
private theorem p5449096657 : Nat.Prime 5449096657 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (37840949, 1)]) (.cons p2 (.cons p3 (.cons p37840949 .nil))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p32089 : Nat.Prime 32089 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem p17135527 : Nat.Prime 17135527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (32089, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p32089 .nil)))) (by decide +kernel)
private theorem p5449097587 : Nat.Prime 5449097587 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (17135527, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p17135527 .nil)))) (by decide +kernel)
private theorem row18453 : Covered 18453 18454 :=
  one (certified_pair (j:=18453) (d:=465) p5449096657 p5449097587 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p219533 : Nat.Prime 219533 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (773, 1)]) (.cons p2 (.cons p71 (.cons p773 .nil))) (by decide +kernel)
private theorem p5449687193 : Nat.Prime 5449687193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (107, 1), (219533, 1)]) (.cons p2 (.cons p29 (.cons p107 (.cons p219533 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1621931 : Nat.Prime 1621931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (241, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p673 .nil)))) (by decide +kernel)
private theorem p544968817 : Nat.Prime 544968817 :=
  certified_prime (a:=61) (f:=[(2, 4), (3, 1), (7, 1), (1621931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1621931 .nil)))) (by decide +kernel)
private theorem p5449688171 : Nat.Prime 5449688171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (544968817, 1)]) (.cons p2 (.cons p5 (.cons p544968817 .nil))) (by decide +kernel)
private theorem row18454 : Covered 18454 18455 :=
  one (certified_pair (j:=18454) (d:=489) p5449687193 p5449688171 (by decide +kernel))
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p13963 : Nat.Prime 13963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p335113 : Nat.Prime 335113 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (13963, 1)]) (.cons p2 (.cons p3 (.cons p13963 .nil))) (by decide +kernel)
private theorem p71714183 : Nat.Prime 71714183 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (335113, 1)]) (.cons p2 (.cons p107 (.cons p335113 .nil))) (by decide +kernel)
private theorem p143428367 : Nat.Prime 143428367 :=
  certified_prime (a:=5) (f:=[(2, 1), (71714183, 1)]) (.cons p2 (.cons p71714183 .nil)) (by decide +kernel)
private theorem p5450277947 : Nat.Prime 5450277947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (143428367, 1)]) (.cons p2 (.cons p19 (.cons p143428367 .nil))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2096261 : Nat.Prime 2096261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (281, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p373 .nil)))) (by decide +kernel)
private theorem p5450278601 : Nat.Prime 5450278601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (2096261, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2096261 .nil)))) (by decide +kernel)
private theorem row18455 : Covered 18455 18456 :=
  one (certified_pair (j:=18455) (d:=327) p5450277947 p5450278601 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p29753 : Nat.Prime 29753 :=
  certified_prime (a:=3) (f:=[(2, 3), (3719, 1)]) (.cons p2 (.cons p3719 .nil)) (by decide +kernel)
private theorem p5450868613 : Nat.Prime 5450868613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (727, 1), (29753, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p727 (.cons p29753 .nil))))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p245071 : Nat.Prime 245071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p389 .nil))))) (by decide +kernel)
private theorem p5450869183 : Nat.Prime 5450869183 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (337, 1), (245071, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p337 (.cons p245071 .nil))))) (by decide +kernel)
private theorem row18456 : Covered 18456 18457 :=
  one (certified_pair (j:=18456) (d:=285) p5450868613 p5450869183 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6151 : Nat.Prime 6151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p85179049 : Nat.Prime 85179049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (577, 1), (6151, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p6151 .nil)))) (by decide +kernel)
private theorem p5451459137 : Nat.Prime 5451459137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (85179049, 1)]) (.cons p2 (.cons p85179049 .nil)) (by decide +kernel)
private theorem p1054441 : Nat.Prime 1054441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p101 .nil))))) (by decide +kernel)
private theorem p5451459971 : Nat.Prime 5451459971 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (47, 1), (1054441, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p1054441 .nil))))) (by decide +kernel)
private theorem row18457 : Covered 18457 18458 :=
  one (certified_pair (j:=18457) (d:=417) p5451459137 p5451459971 (by decide +kernel))
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p34075309 : Nat.Prime 34075309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (193, 1), (14713, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p14713 .nil)))) (by decide +kernel)
private theorem p5452049441 : Nat.Prime 5452049441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (34075309, 1)]) (.cons p2 (.cons p5 (.cons p34075309 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5452051043 : Nat.Prime 5452051043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (197, 1), (227, 1), (1297, 1)]) (.cons p2 (.cons p47 (.cons p197 (.cons p227 (.cons p1297 .nil))))) (by decide +kernel)
private theorem row18458 : Covered 18458 18459 :=
  one (certified_pair (j:=18458) (d:=801) p5452049441 p5452051043 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p22093 : Nat.Prime 22093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p5452640773 : Nat.Prime 5452640773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (131, 1), (157, 1), (22093, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p157 (.cons p22093 .nil))))) (by decide +kernel)
private theorem p5452641151 : Nat.Prime 5452641151 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 3), (31, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p881 .nil)))))) (by decide +kernel)
private theorem row18459 : Covered 18459 18460 :=
  one (certified_pair (j:=18459) (d:=189) p5452640773 p5452641151 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p81101 : Nat.Prime 81101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p272661563 : Nat.Prime 272661563 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 2), (81101, 1)]) (.cons p2 (.cons p41 (.cons p81101 .nil))) (by decide +kernel)
private theorem p5453231261 : Nat.Prime 5453231261 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (272661563, 1)]) (.cons p2 (.cons p5 (.cons p272661563 .nil))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p356467 : Nat.Prime 356467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p491 .nil)))) (by decide +kernel)
private theorem p5453232167 : Nat.Prime 5453232167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7649, 1), (356467, 1)]) (.cons p2 (.cons p7649 (.cons p356467 .nil))) (by decide +kernel)
private theorem row18460 : Covered 18460 18461 :=
  one (certified_pair (j:=18460) (d:=453) p5453231261 p5453232167 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6508141 : Nat.Prime 6508141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (3499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p3499 .nil))))) (by decide +kernel)
private theorem p5453822159 : Nat.Prime 5453822159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (419, 1), (6508141, 1)]) (.cons p2 (.cons p419 (.cons p6508141 .nil))) (by decide +kernel)
private theorem p5453822837 : Nat.Prime 5453822837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (17, 1), (23, 2), (179, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p23 (.cons p179 .nil)))))) (by decide +kernel)
private theorem row18461 : Covered 18461 18462 :=
  one (certified_pair (j:=18461) (d:=339) p5453822159 p5453822837 (by decide +kernel))
private theorem p450257 : Nat.Prime 450257 :=
  certified_prime (a:=3) (f:=[(2, 4), (107, 1), (263, 1)]) (.cons p2 (.cons p107 (.cons p263 .nil))) (by decide +kernel)
private theorem p5454413299 : Nat.Prime 5454413299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (673, 1), (450257, 1)]) (.cons p2 (.cons p3 (.cons p673 (.cons p450257 .nil)))) (by decide +kernel)
private theorem p1248721 : Nat.Prime 1248721 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p5454413329 : Nat.Prime 5454413329 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (1248721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1248721 .nil))))) (by decide +kernel)
private theorem row18462 : Covered 18462 18463 :=
  one (certified_pair (j:=18462) (d:=15) p5454413299 p5454413329 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p113645899 : Nat.Prime 113645899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (277, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p277 (.cons p991 .nil))))) (by decide +kernel)
private theorem p1363750789 : Nat.Prime 1363750789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (113645899, 1)]) (.cons p2 (.cons p3 (.cons p113645899 .nil))) (by decide +kernel)
private theorem p5455003157 : Nat.Prime 5455003157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1363750789, 1)]) (.cons p2 (.cons p1363750789 .nil)) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p5455005167 : Nat.Prime 5455005167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (113, 1), (839, 1), (2213, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p839 (.cons p2213 .nil))))) (by decide +kernel)
private theorem row18463 : Covered 18463 18464 :=
  one (certified_pair (j:=18463) (d:=1005) p5455003157 p5455005167 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5455594721 : Nat.Prime 5455594721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (1847, 1), (18461, 1)]) (.cons p2 (.cons p5 (.cons p1847 (.cons p18461 .nil)))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p11987 : Nat.Prime 11987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p13 (.cons p461 .nil))) (by decide +kernel)
private theorem p5455595363 : Nat.Prime 5455595363 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (29, 1), (59, 1), (11987, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p59 (.cons p11987 .nil)))))) (by decide +kernel)
private theorem row18464 : Covered 18464 18465 :=
  one (certified_pair (j:=18464) (d:=321) p5455594721 p5455595363 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p13687 : Nat.Prime 13687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p2281 .nil))) (by decide +kernel)
private theorem p82669481 : Nat.Prime 82669481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (151, 1), (13687, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p13687 .nil)))) (by decide +kernel)
private theorem p5456185747 : Nat.Prime 5456185747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (82669481, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p82669481 .nil)))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p22734109 : Nat.Prime 22734109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (19, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p5456186161 : Nat.Prime 5456186161 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (22734109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22734109 .nil)))) (by decide +kernel)
private theorem row18465 : Covered 18465 18466 :=
  one (certified_pair (j:=18465) (d:=207) p5456185747 p5456186161 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p503207 : Nat.Prime 503207 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (89, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p257 .nil)))) (by decide +kernel)
private theorem p5456776709 : Nat.Prime 5456776709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2711, 1), (503207, 1)]) (.cons p2 (.cons p2711 (.cons p503207 .nil))) (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 :=
  certified_prime (a:=3) (f:=[(2, 5), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p7557863 : Nat.Prime 7557863 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (31, 1), (9377, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p9377 .nil)))) (by decide +kernel)
private theorem p5456777087 : Nat.Prime 5456777087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 2), (7557863, 1)]) (.cons p2 (.cons p19 (.cons p7557863 .nil))) (by decide +kernel)
private theorem row18466 : Covered 18466 18467 :=
  one (certified_pair (j:=18466) (d:=189) p5456776709 p5456777087 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p3275731 : Nat.Prime 3275731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2141 .nil))))) (by decide +kernel)
private theorem p5457367847 : Nat.Prime 5457367847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (3275731, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p3275731 .nil)))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1881851 : Nat.Prime 1881851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (61, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p617 .nil)))) (by decide +kernel)
private theorem p5457367901 : Nat.Prime 5457367901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (1881851, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1881851 .nil)))) (by decide +kernel)
private theorem row18467 : Covered 18467 18468 :=
  one (certified_pair (j:=18467) (d:=27) p5457367847 p5457367901 (by decide +kernel))
private theorem p5457957877 : Nat.Prime 5457957877 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 5), (7, 1), (29, 1), (139, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p139 (.cons p199 .nil)))))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p3539533 : Nat.Prime 3539533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (137, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2153 .nil)))) (by decide +kernel)
private theorem p5457959887 : Nat.Prime 5457959887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (257, 1), (3539533, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p3539533 .nil)))) (by decide +kernel)
private theorem row18468 : Covered 18468 18469 :=
  one (certified_pair (j:=18468) (d:=1005) p5457957877 p5457959887 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p5458549847 : Nat.Prime 5458549847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (223, 1), (283, 1), (733, 1)]) (.cons p2 (.cons p59 (.cons p223 (.cons p283 (.cons p733 .nil))))) (by decide +kernel)
private theorem p15937 : Nat.Prime 15937 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p85627 : Nat.Prime 85627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (67, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5458549997 : Nat.Prime 5458549997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (15937, 1), (85627, 1)]) (.cons p2 (.cons p15937 (.cons p85627 .nil))) (by decide +kernel)
private theorem row18469 : Covered 18469 18470 :=
  one (certified_pair (j:=18469) (d:=75) p5458549847 p5458549997 (by decide +kernel))
private theorem p5459140961 : Nat.Prime 5459140961 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 5), (5, 1), (7, 2), (13, 1), (29, 1), (1847, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p29 (.cons p1847 .nil)))))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p46263907 : Nat.Prime 46263907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (59, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p5459141027 : Nat.Prime 5459141027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (46263907, 1)]) (.cons p2 (.cons p59 (.cons p46263907 .nil))) (by decide +kernel)
private theorem row18470 : Covered 18470 18471 :=
  one (certified_pair (j:=18470) (d:=33) p5459140961 p5459141027 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p5459731999 : Nat.Prime 5459731999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 3), (1567, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1567 (.cons p1693 .nil))))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p5459732197 : Nat.Prime 5459732197 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (73, 1), (727, 1), (8573, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p727 (.cons p8573 .nil))))) (by decide +kernel)
private theorem row18471 : Covered 18471 18472 :=
  one (certified_pair (j:=18471) (d:=99) p5459731999 p5459732197 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p5460322661 : Nat.Prime 5460322661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (83, 1), (89, 1), (2843, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p89 (.cons p2843 .nil)))))) (by decide +kernel)
private theorem p13913 : Nat.Prime 13913 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (47, 1)]) (.cons p2 (.cons p37 (.cons p47 .nil))) (by decide +kernel)
private theorem p5460323807 : Nat.Prime 5460323807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 2), (97, 1), (13913, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 (.cons p13913 .nil))))) (by decide +kernel)
private theorem row18472 : Covered 18472 18473 :=
  one (certified_pair (j:=18472) (d:=573) p5460322661 p5460323807 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p42557 : Nat.Prime 42557 :=
  certified_prime (a:=2) (f:=[(2, 2), (10639, 1)]) (.cons p2 (.cons p10639 .nil)) (by decide +kernel)
private theorem p68261429 : Nat.Prime 68261429 :=
  certified_prime (a:=2) (f:=[(2, 2), (401, 1), (42557, 1)]) (.cons p2 (.cons p401 (.cons p42557 .nil))) (by decide +kernel)
private theorem p5460914321 : Nat.Prime 5460914321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (68261429, 1)]) (.cons p2 (.cons p5 (.cons p68261429 .nil))) (by decide +kernel)
private theorem p9751633 : Nat.Prime 9751633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 2), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p73 .nil))))) (by decide +kernel)
private theorem p2730457241 : Nat.Prime 2730457241 :=
  certified_prime (a:=12) (f:=[(2, 3), (5, 1), (7, 1), (9751633, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9751633 .nil)))) (by decide +kernel)
private theorem p5460914483 : Nat.Prime 5460914483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2730457241, 1)]) (.cons p2 (.cons p2730457241 .nil)) (by decide +kernel)
private theorem row18473 : Covered 18473 18474 :=
  one (certified_pair (j:=18473) (d:=81) p5460914321 p5460914483 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p5461505593 : Nat.Prime 5461505593 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (227, 1), (503, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p503 (.cons p1993 .nil))))) (by decide +kernel)
private theorem p136777 : Nat.Prime 136777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p139 .nil)))) (by decide +kernel)
private theorem p5461505611 : Nat.Prime 5461505611 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 3), (136777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p136777 .nil))))) (by decide +kernel)
private theorem row18474 : Covered 18474 18475 :=
  one (certified_pair (j:=18474) (d:=9) p5461505593 p5461505611 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p534661 : Nat.Prime 534661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p5462096777 : Nat.Prime 5462096777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1277, 1), (534661, 1)]) (.cons p2 (.cons p1277 (.cons p534661 .nil))) (by decide +kernel)
private theorem p615101 : Nat.Prime 615101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (6151, 1)]) (.cons p2 (.cons p5 (.cons p6151 .nil))) (by decide +kernel)
private theorem p546209689 : Nat.Prime 546209689 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (37, 1), (615101, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p615101 .nil)))) (by decide +kernel)
private theorem p5462096891 : Nat.Prime 5462096891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (546209689, 1)]) (.cons p2 (.cons p5 (.cons p546209689 .nil))) (by decide +kernel)
private theorem row18475 : Covered 18475 18476 :=
  one (certified_pair (j:=18475) (d:=57) p5462096777 p5462096891 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p14423 : Nat.Prime 14423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7211, 1)]) (.cons p2 (.cons p7211 .nil)) (by decide +kernel)
private theorem p86539 : Nat.Prime 86539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14423, 1)]) (.cons p2 (.cons p3 (.cons p14423 .nil))) (by decide +kernel)
private theorem p5462687837 : Nat.Prime 5462687837 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (43, 1), (367, 1), (86539, 1)]) (.cons p2 (.cons p43 (.cons p367 (.cons p86539 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p47092141 : Nat.Prime 47092141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (397, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397 (.cons p659 .nil))))) (by decide +kernel)
private theorem p2731344179 : Nat.Prime 2731344179 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (47092141, 1)]) (.cons p2 (.cons p29 (.cons p47092141 .nil))) (by decide +kernel)
private theorem p5462688359 : Nat.Prime 5462688359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2731344179, 1)]) (.cons p2 (.cons p2731344179 .nil)) (by decide +kernel)
private theorem row18476 : Covered 18476 18477 :=
  one (certified_pair (j:=18476) (d:=261) p5462687837 p5462688359 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p4485451 : Nat.Prime 4485451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1759 .nil))))) (by decide +kernel)
private theorem p5463279319 : Nat.Prime 5463279319 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (4485451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p4485451 .nil))))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p50585921 : Nat.Prime 50585921 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (11, 1), (2053, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p2053 .nil))))) (by decide +kernel)
private theorem p5463279469 : Nat.Prime 5463279469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (50585921, 1)]) (.cons p2 (.cons p3 (.cons p50585921 .nil))) (by decide +kernel)
private theorem row18477 : Covered 18477 18478 :=
  one (certified_pair (j:=18477) (d:=75) p5463279319 p5463279469 (by decide +kernel))
private theorem p245501 : Nat.Prime 245501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (491, 1)]) (.cons p2 (.cons p5 (.cons p491 .nil))) (by decide +kernel)
private theorem p5463870257 : Nat.Prime 5463870257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (107, 1), (245501, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p245501 .nil)))) (by decide +kernel)
private theorem p24103 : Nat.Prime 24103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p530267 : Nat.Prime 530267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (24103, 1)]) (.cons p2 (.cons p11 (.cons p24103 .nil))) (by decide +kernel)
private theorem p341491949 : Nat.Prime 341491949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (530267, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p530267 .nil)))) (by decide +kernel)
private theorem p2731935593 : Nat.Prime 2731935593 :=
  certified_prime (a:=3) (f:=[(2, 3), (341491949, 1)]) (.cons p2 (.cons p341491949 .nil)) (by decide +kernel)
private theorem p5463871187 : Nat.Prime 5463871187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2731935593, 1)]) (.cons p2 (.cons p2731935593 .nil)) (by decide +kernel)
private theorem row18478 : Covered 18478 18479 :=
  one (certified_pair (j:=18478) (d:=465) p5463870257 p5463871187 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p50671 : Nat.Prime 50671 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p563 .nil)))) (by decide +kernel)
private theorem p5464461983 : Nat.Prime 5464461983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (7703, 1), (50671, 1)]) (.cons p2 (.cons p7 (.cons p7703 (.cons p50671 .nil)))) (by decide +kernel)
private theorem p48179 : Nat.Prime 48179 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5464462181 : Nat.Prime 5464462181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (107, 1), (48179, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p107 (.cons p48179 .nil))))) (by decide +kernel)
private theorem row18479 : Covered 18479 18480 :=
  one (certified_pair (j:=18479) (d:=99) p5464461983 p5464462181 (by decide +kernel))
private theorem p11927 : Nat.Prime 11927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p67 (.cons p89 .nil))) (by decide +kernel)
private theorem p882599 : Nat.Prime 882599 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (11927, 1)]) (.cons p2 (.cons p37 (.cons p11927 .nil))) (by decide +kernel)
private theorem p21182377 : Nat.Prime 21182377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (882599, 1)]) (.cons p2 (.cons p3 (.cons p882599 .nil))) (by decide +kernel)
private theorem p5465053267 : Nat.Prime 5465053267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (21182377, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p21182377 .nil)))) (by decide +kernel)
private theorem p22771057 : Nat.Prime 22771057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p61 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p5465053681 : Nat.Prime 5465053681 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (22771057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22771057 .nil)))) (by decide +kernel)
private theorem row18480 : Covered 18480 18481 :=
  one (certified_pair (j:=18480) (d:=207) p5465053267 p5465053681 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p12323 : Nat.Prime 12323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p61 (.cons p101 .nil))) (by decide +kernel)
private theorem p118818367 : Nat.Prime 118818367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1607, 1), (12323, 1)]) (.cons p2 (.cons p3 (.cons p1607 (.cons p12323 .nil)))) (by decide +kernel)
private theorem p5465644883 : Nat.Prime 5465644883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (118818367, 1)]) (.cons p2 (.cons p23 (.cons p118818367 .nil))) (by decide +kernel)
private theorem p3753877 : Nat.Prime 3753877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p29 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p5465644913 : Nat.Prime 5465644913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (3753877, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3753877 .nil)))) (by decide +kernel)
private theorem row18481 : Covered 18481 18482 :=
  one (certified_pair (j:=18481) (d:=15) p5465644883 p5465644913 (by decide +kernel))
private theorem p5466236351 : Nat.Prime 5466236351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (23, 2), (73, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p73 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p5281 : Nat.Prime 5281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5466236357 : Nat.Prime 5466236357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (5281, 2)]) (.cons p2 (.cons p7 (.cons p5281 .nil))) (by decide +kernel)
private theorem row18482 : Covered 18482 18483 :=
  one (certified_pair (j:=18482) (d:=3) p5466236351 p5466236357 (by decide +kernel))
private theorem p303712657 : Nat.Prime 303712657 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (61, 1), (79, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p79 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p5466827827 : Nat.Prime 5466827827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (303712657, 1)]) (.cons p2 (.cons p3 (.cons p303712657 .nil))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p149269 : Nat.Prime 149269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1777 .nil)))) (by decide +kernel)
private theorem p5466827857 : Nat.Prime 5466827857 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (109, 1), (149269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p149269 .nil))))) (by decide +kernel)
private theorem row18483 : Covered 18483 18484 :=
  one (certified_pair (j:=18483) (d:=15) p5466827827 p5466827857 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p34819 : Nat.Prime 34819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p829 .nil)))) (by decide +kernel)
private theorem p5467418657 : Nat.Prime 5467418657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (701, 1), (34819, 1)]) (.cons p2 (.cons p7 (.cons p701 (.cons p34819 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p24229 : Nat.Prime 24229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (673, 1)]) (.cons p2 (.cons p3 (.cons p673 .nil))) (by decide +kernel)
private theorem p6493373 : Nat.Prime 6493373 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (24229, 1)]) (.cons p2 (.cons p67 (.cons p24229 .nil))) (by decide +kernel)
private theorem p5467420067 : Nat.Prime 5467420067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (421, 1), (6493373, 1)]) (.cons p2 (.cons p421 (.cons p6493373 .nil))) (by decide +kernel)
private theorem row18484 : Covered 18484 18485 :=
  one (certified_pair (j:=18484) (d:=705) p5467418657 p5467420067 (by decide +kernel))
private theorem p18493 : Nat.Prime 18493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p78114433 : Nat.Prime 78114433 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (11, 1), (18493, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p18493 .nil)))) (by decide +kernel)
private theorem p5468010311 : Nat.Prime 5468010311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (78114433, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p78114433 .nil)))) (by decide +kernel)
private theorem p4438321 : Nat.Prime 4438321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (18493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18493 .nil)))) (by decide +kernel)
private theorem p124272989 : Nat.Prime 124272989 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4438321, 1)]) (.cons p2 (.cons p7 (.cons p4438321 .nil))) (by decide +kernel)
private theorem p5468011517 : Nat.Prime 5468011517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (124272989, 1)]) (.cons p2 (.cons p11 (.cons p124272989 .nil))) (by decide +kernel)
private theorem row18485 : Covered 18485 18486 :=
  one (certified_pair (j:=18485) (d:=603) p5468010311 p5468011517 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p312563 : Nat.Prime 312563 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (317, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p317 .nil)))) (by decide +kernel)
private theorem p101270413 : Nat.Prime 101270413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (312563, 1)]) (.cons p2 (.cons p3 (.cons p312563 .nil))) (by decide +kernel)
private theorem p5468602303 : Nat.Prime 5468602303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (101270413, 1)]) (.cons p2 (.cons p3 (.cons p101270413 .nil))) (by decide +kernel)
private theorem p5425201 : Nat.Prime 5425201 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p137 .nil))))) (by decide +kernel)
private theorem p65102413 : Nat.Prime 65102413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (5425201, 1)]) (.cons p2 (.cons p3 (.cons p5425201 .nil))) (by decide +kernel)
private theorem p5468602693 : Nat.Prime 5468602693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (65102413, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p65102413 .nil)))) (by decide +kernel)
private theorem row18486 : Covered 18486 18487 :=
  one (certified_pair (j:=18486) (d:=195) p5468602303 p5468602693 (by decide +kernel))
private theorem p5159617 : Nat.Prime 5159617 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (11, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p349 .nil))))) (by decide +kernel)
private theorem p5469194021 : Nat.Prime 5469194021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (5159617, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p5159617 .nil)))) (by decide +kernel)
private theorem p57653 : Nat.Prime 57653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p71 .nil)))) (by decide +kernel)
private theorem p390656729 : Nat.Prime 390656729 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (11, 2), (57653, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p57653 .nil)))) (by decide +kernel)
private theorem p5469194207 : Nat.Prime 5469194207 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (7, 1), (390656729, 1)]) (.cons p2 (.cons p7 (.cons p390656729 .nil))) (by decide +kernel)
private theorem row18487 : Covered 18487 18488 :=
  one (certified_pair (j:=18487) (d:=93) p5469194021 p5469194207 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p55813 : Nat.Prime 55813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4651, 1)]) (.cons p2 (.cons p3 (.cons p4651 .nil))) (by decide +kernel)
private theorem p5469785627 : Nat.Prime 5469785627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (2579, 1), (55813, 1)]) (.cons p2 (.cons p19 (.cons p2579 (.cons p55813 .nil)))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p5469785897 : Nat.Prime 5469785897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (101, 1), (311, 1), (21767, 1)]) (.cons p2 (.cons p101 (.cons p311 (.cons p21767 .nil)))) (by decide +kernel)
private theorem row18488 : Covered 18488 18489 :=
  one (certified_pair (j:=18488) (d:=135) p5469785627 p5469785897 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p485479 : Nat.Prime 485479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (3853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3853 .nil)))) (by decide +kernel)
private theorem p5470377373 : Nat.Prime 5470377373 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (313, 1), (485479, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p485479 .nil)))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5470377511 : Nat.Prime 5470377511 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (53, 1), (383, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 (.cons p383 (.cons p691 .nil))))))) (by decide +kernel)
private theorem row18489 : Covered 18489 18490 :=
  one (certified_pair (j:=18489) (d:=69) p5470377373 p5470377511 (by decide +kernel))
private theorem p6771001 : Nat.Prime 6771001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3), (37, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p61 .nil))))) (by decide +kernel)
private theorem p5470968809 : Nat.Prime 5470968809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (101, 1), (6771001, 1)]) (.cons p2 (.cons p101 (.cons p6771001 .nil))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p31573 : Nat.Prime 31573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p113978531 : Nat.Prime 113978531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 2), (31573, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31573 .nil)))) (by decide +kernel)
private theorem p683871187 : Nat.Prime 683871187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (113978531, 1)]) (.cons p2 (.cons p3 (.cons p113978531 .nil))) (by decide +kernel)
private theorem p2735484749 : Nat.Prime 2735484749 :=
  certified_prime (a:=2) (f:=[(2, 2), (683871187, 1)]) (.cons p2 (.cons p683871187 .nil)) (by decide +kernel)
private theorem p5470969499 : Nat.Prime 5470969499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2735484749, 1)]) (.cons p2 (.cons p2735484749 .nil)) (by decide +kernel)
private theorem row18490 : Covered 18490 18491 :=
  one (certified_pair (j:=18490) (d:=345) p5470968809 p5470969499 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5471560697 : Nat.Prime 5471560697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 3), (449, 1), (4441, 1)]) (.cons p2 (.cons p7 (.cons p449 (.cons p4441 .nil)))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p607007 : Nat.Prime 607007 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (1361, 1)]) (.cons p2 (.cons p223 (.cons p1361 .nil))) (by decide +kernel)
private theorem p5471561099 : Nat.Prime 5471561099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4507, 1), (607007, 1)]) (.cons p2 (.cons p4507 (.cons p607007 .nil))) (by decide +kernel)
private theorem row18491 : Covered 18491 18492 :=
  one (certified_pair (j:=18491) (d:=201) p5471560697 p5471561099 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p125261 : Nat.Prime 125261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6263, 1)]) (.cons p2 (.cons p5 (.cons p6263 .nil))) (by decide +kernel)
private theorem p5472152047 : Nat.Prime 5472152047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (809, 1), (125261, 1)]) (.cons p2 (.cons p3 (.cons p809 (.cons p125261 .nil)))) (by decide +kernel)
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p18240511 : Nat.Prime 18240511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (8329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p8329 .nil))))) (by decide +kernel)
private theorem p5472153301 : Nat.Prime 5472153301 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (18240511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18240511 .nil)))) (by decide +kernel)
private theorem row18492 : Covered 18492 18493 :=
  one (certified_pair (j:=18492) (d:=627) p5472152047 p5472153301 (by decide +kernel))
private theorem p171023261 : Nat.Prime 171023261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (103, 1), (1361, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p103 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p5472744353 : Nat.Prime 5472744353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (171023261, 1)]) (.cons p2 (.cons p171023261 .nil)) (by decide +kernel)
private theorem p405689 : Nat.Prime 405689 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5472744611 : Nat.Prime 5472744611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (71, 1), (405689, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p71 (.cons p405689 .nil))))) (by decide +kernel)
private theorem row18493 : Covered 18493 18494 :=
  one (certified_pair (j:=18493) (d:=129) p5472744353 p5472744611 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p22697 : Nat.Prime 22697 :=
  certified_prime (a:=3) (f:=[(2, 3), (2837, 1)]) (.cons p2 (.cons p2837 .nil)) (by decide +kernel)
private theorem p5473336157 : Nat.Prime 5473336157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 2), (167, 1), (22697, 1)]) (.cons p2 (.cons p19 (.cons p167 (.cons p22697 .nil)))) (by decide +kernel)
private theorem p379513 : Nat.Prime 379513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p5473336487 : Nat.Prime 5473336487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7211, 1), (379513, 1)]) (.cons p2 (.cons p7211 (.cons p379513 .nil))) (by decide +kernel)
private theorem row18494 : Covered 18494 18495 :=
  one (certified_pair (j:=18494) (d:=165) p5473336157 p5473336487 (by decide +kernel))
private theorem p38013389 : Nat.Prime 38013389 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (67, 1), (881, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p67 (.cons p881 .nil))))) (by decide +kernel)
private theorem p5473928017 : Nat.Prime 5473928017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (38013389, 1)]) (.cons p2 (.cons p3 (.cons p38013389 .nil))) (by decide +kernel)
private theorem p27397 : Nat.Prime 27397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p821911 : Nat.Prime 821911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (27397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27397 .nil)))) (by decide +kernel)
private theorem p4931467 : Nat.Prime 4931467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (821911, 1)]) (.cons p2 (.cons p3 (.cons p821911 .nil))) (by decide +kernel)
private theorem p5473928371 : Nat.Prime 5473928371 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (4931467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p4931467 .nil))))) (by decide +kernel)
private theorem row18495 : Covered 18495 18496 :=
  one (certified_pair (j:=18495) (d:=177) p5473928017 p5473928371 (by decide +kernel))
private theorem p39953 : Nat.Prime 39953 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p227 .nil))) (by decide +kernel)
private theorem p5474519873 : Nat.Prime 5474519873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (2141, 1), (39953, 1)]) (.cons p2 (.cons p2141 (.cons p39953 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p23327 : Nat.Prime 23327 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (109, 1)]) (.cons p2 (.cons p107 (.cons p109 .nil))) (by decide +kernel)
private theorem p5474520323 : Nat.Prime 5474520323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (271, 1), (433, 1), (23327, 1)]) (.cons p2 (.cons p271 (.cons p433 (.cons p23327 .nil)))) (by decide +kernel)
private theorem row18496 : Covered 18496 18497 :=
  one (certified_pair (j:=18496) (d:=225) p5474519873 p5474520323 (by decide +kernel))
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p136877791 : Nat.Prime 136877791 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (83, 1), (7853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p7853 .nil)))))) (by decide +kernel)
private theorem p5475111641 : Nat.Prime 5475111641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (136877791, 1)]) (.cons p2 (.cons p5 (.cons p136877791 .nil))) (by decide +kernel)
private theorem p17761 : Nat.Prime 17761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5475112427 : Nat.Prime 5475112427 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (97, 1), (227, 1), (17761, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p227 (.cons p17761 .nil))))) (by decide +kernel)
private theorem row18497 : Covered 18497 18498 :=
  one (certified_pair (j:=18497) (d:=393) p5475111641 p5475112427 (by decide +kernel))
private theorem p11939 : Nat.Prime 11939 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p47 (.cons p127 .nil))) (by decide +kernel)
private theorem p5475702961 : Nat.Prime 5475702961 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 2), (5, 1), (7, 2), (13, 1), (11939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p11939 .nil)))))) (by decide +kernel)
private theorem p29789 : Nat.Prime 29789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (677, 1)]) (.cons p2 (.cons p11 (.cons p677 .nil))) (by decide +kernel)
private theorem p536203 : Nat.Prime 536203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29789, 1)]) (.cons p2 (.cons p3 (.cons p29789 .nil))) (by decide +kernel)
private theorem p912617507 : Nat.Prime 912617507 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (37, 1), (536203, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p536203 .nil)))) (by decide +kernel)
private theorem p5475705043 : Nat.Prime 5475705043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (912617507, 1)]) (.cons p2 (.cons p3 (.cons p912617507 .nil))) (by decide +kernel)
private theorem row18498 : Covered 18498 18499 :=
  one (certified_pair (j:=18498) (d:=1041) p5475702961 p5475705043 (by decide +kernel))
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p949427 : Nat.Prime 949427 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (4201, 1)]) (.cons p2 (.cons p113 (.cons p4201 .nil))) (by decide +kernel)
private theorem p5476294937 : Nat.Prime 5476294937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (103, 1), (949427, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p949427 .nil)))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p16396099 : Nat.Prime 16396099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (683, 1), (4001, 1)]) (.cons p2 (.cons p3 (.cons p683 (.cons p4001 .nil)))) (by decide +kernel)
private theorem p5476297067 : Nat.Prime 5476297067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (167, 1), (16396099, 1)]) (.cons p2 (.cons p167 (.cons p16396099 .nil))) (by decide +kernel)
private theorem row18499 : Covered 18499 18500 :=
  one (certified_pair (j:=18499) (d:=1065) p5476294937 p5476297067 (by decide +kernel))
private theorem p23879 : Nat.Prime 23879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11939, 1)]) (.cons p2 (.cons p11939 .nil)) (by decide +kernel)
private theorem p11223131 : Nat.Prime 11223131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (47, 1), (23879, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p23879 .nil)))) (by decide +kernel)
private theorem p5476887929 : Nat.Prime 5476887929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (61, 1), (11223131, 1)]) (.cons p2 (.cons p61 (.cons p11223131 .nil))) (by decide +kernel)
private theorem p32537 : Nat.Prime 32537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p2738444069 : Nat.Prime 2738444069 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (397, 1), (32537, 1)]) (.cons p2 (.cons p53 (.cons p397 (.cons p32537 .nil)))) (by decide +kernel)
private theorem p5476888139 : Nat.Prime 5476888139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2738444069, 1)]) (.cons p2 (.cons p2738444069 .nil)) (by decide +kernel)
private theorem row18500 : Covered 18500 18501 :=
  one (certified_pair (j:=18500) (d:=105) p5476887929 p5476888139 (by decide +kernel))
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p4519373 : Nat.Prime 4519373 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (7901, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p7901 .nil)))) (by decide +kernel)
private theorem p5477480077 : Nat.Prime 5477480077 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (101, 1), (4519373, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p4519373 .nil)))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p47779 : Nat.Prime 47779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7963, 1)]) (.cons p2 (.cons p3 (.cons p7963 .nil))) (by decide +kernel)
private theorem p5477480119 : Nat.Prime 5477480119 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (193, 1), (47779, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p47779 .nil))))) (by decide +kernel)
private theorem row18501 : Covered 18501 18502 :=
  one (certified_pair (j:=18501) (d:=21) p5477480077 p5477480119 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p346933 : Nat.Prime 346933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p419 .nil)))) (by decide +kernel)
private theorem p5478072071 : Nat.Prime 5478072071 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (1579, 1), (346933, 1)]) (.cons p2 (.cons p5 (.cons p1579 (.cons p346933 .nil)))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p80559887 : Nat.Prime 80559887 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (31, 1), (6217, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 (.cons p6217 .nil))))) (by decide +kernel)
private theorem p5478072317 : Nat.Prime 5478072317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (80559887, 1)]) (.cons p2 (.cons p17 (.cons p80559887 .nil))) (by decide +kernel)
private theorem row18502 : Covered 18502 18503 :=
  one (certified_pair (j:=18502) (d:=123) p5478072071 p5478072317 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p109661 : Nat.Prime 109661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (5483, 1)]) (.cons p2 (.cons p5 (.cons p5483 .nil))) (by decide +kernel)
private theorem p2739331781 : Nat.Prime 2739331781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1249, 1), (109661, 1)]) (.cons p2 (.cons p5 (.cons p1249 (.cons p109661 .nil)))) (by decide +kernel)
private theorem p5478663563 : Nat.Prime 5478663563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2739331781, 1)]) (.cons p2 (.cons p2739331781 .nil)) (by decide +kernel)
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p19566661 : Nat.Prime 19566661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (19183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19183 .nil))))) (by decide +kernel)
private theorem p5478665081 : Nat.Prime 5478665081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19566661, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19566661 .nil)))) (by decide +kernel)
private theorem row18503 : Covered 18503 18504 :=
  one (certified_pair (j:=18503) (d:=759) p5478663563 p5478665081 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p27427 : Nat.Prime 27427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p653 .nil)))) (by decide +kernel)
private theorem p5479256353 : Nat.Prime 5479256353 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (2081, 1), (27427, 1)]) (.cons p2 (.cons p3 (.cons p2081 (.cons p27427 .nil)))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p20293543 : Nat.Prime 20293543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (457, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p2467 .nil)))) (by decide +kernel)
private theorem p5479256611 : Nat.Prime 5479256611 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (20293543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20293543 .nil)))) (by decide +kernel)
private theorem row18504 : Covered 18504 18505 :=
  one (certified_pair (j:=18504) (d:=129) p5479256353 p5479256611 (by decide +kernel))
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5479848431 : Nat.Prime 5479848431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (79, 1), (139, 1), (7129, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p139 (.cons p7129 .nil)))))) (by decide +kernel)
private theorem p2718179 : Nat.Prime 2718179 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (233, 1), (307, 1)]) (.cons p2 (.cons p19 (.cons p233 (.cons p307 .nil)))) (by decide +kernel)
private theorem p114163519 : Nat.Prime 114163519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2718179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2718179 .nil)))) (by decide +kernel)
private theorem p1369962229 : Nat.Prime 1369962229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (114163519, 1)]) (.cons p2 (.cons p3 (.cons p114163519 .nil))) (by decide +kernel)
private theorem p5479848917 : Nat.Prime 5479848917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1369962229, 1)]) (.cons p2 (.cons p1369962229 .nil)) (by decide +kernel)
private theorem row18505 : Covered 18505 18506 :=
  one (certified_pair (j:=18505) (d:=243) p5479848431 p5479848917 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p144169 : Nat.Prime 144169 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (6007, 1)]) (.cons p2 (.cons p3 (.cons p6007 .nil))) (by decide +kernel)
private theorem p5480440367 : Nat.Prime 5480440367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (229, 1), (144169, 1)]) (.cons p2 (.cons p83 (.cons p229 (.cons p144169 .nil)))) (by decide +kernel)
private theorem p70891 : Nat.Prime 70891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p139 .nil))))) (by decide +kernel)
private theorem p5480441429 : Nat.Prime 5480441429 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (7, 1), (11, 1), (251, 1), (70891, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p251 (.cons p70891 .nil))))) (by decide +kernel)
private theorem row18506 : Covered 18506 18507 :=
  one (certified_pair (j:=18506) (d:=531) p5480440367 p5480441429 (by decide +kernel))
private theorem p458357 : Nat.Prime 458357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (37, 1), (163, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p163 .nil)))) (by decide +kernel)
private theorem p5481033007 : Nat.Prime 5481033007 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1993, 1), (458357, 1)]) (.cons p2 (.cons p3 (.cons p1993 (.cons p458357 .nil)))) (by decide +kernel)
private theorem p11257 : Nat.Prime 11257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5481033301 : Nat.Prime 5481033301 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (541, 1), (11257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p541 (.cons p11257 .nil))))) (by decide +kernel)
private theorem row18507 : Covered 18507 18508 :=
  one (certified_pair (j:=18507) (d:=147) p5481033007 p5481033301 (by decide +kernel))
private theorem p159721 : Nat.Prime 159721 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p12458239 : Nat.Prime 12458239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (159721, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p159721 .nil)))) (by decide +kernel)
private theorem p49832957 : Nat.Prime 49832957 :=
  certified_prime (a:=2) (f:=[(2, 2), (12458239, 1)]) (.cons p2 (.cons p12458239 .nil)) (by decide +kernel)
private theorem p5481625271 : Nat.Prime 5481625271 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (49832957, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p49832957 .nil)))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p998111 : Nat.Prime 998111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (151, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p661 .nil)))) (by decide +kernel)
private theorem p5481625613 : Nat.Prime 5481625613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1373, 1), (998111, 1)]) (.cons p2 (.cons p1373 (.cons p998111 .nil))) (by decide +kernel)
private theorem row18508 : Covered 18508 18509 :=
  one (certified_pair (j:=18508) (d:=171) p5481625271 p5481625613 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1920889 : Nat.Prime 1920889 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 3), (8893, 1)]) (.cons p2 (.cons p3 (.cons p8893 .nil))) (by decide +kernel)
private theorem p5482217207 : Nat.Prime 5482217207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1427, 1), (1920889, 1)]) (.cons p2 (.cons p1427 (.cons p1920889 .nil))) (by decide +kernel)
private theorem p1454941 : Nat.Prime 1454941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (59, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p137 .nil))))) (by decide +kernel)
private theorem p8729647 : Nat.Prime 8729647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1454941, 1)]) (.cons p2 (.cons p3 (.cons p1454941 .nil))) (by decide +kernel)
private theorem p5482218317 : Nat.Prime 5482218317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (157, 1), (8729647, 1)]) (.cons p2 (.cons p157 (.cons p8729647 .nil))) (by decide +kernel)
private theorem row18509 : Covered 18509 18510 :=
  one (certified_pair (j:=18509) (d:=555) p5482217207 p5482218317 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p3872041 : Nat.Prime 3872041 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p787 .nil))))) (by decide +kernel)
private theorem p5482810057 : Nat.Prime 5482810057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (59, 1), (3872041, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p3872041 .nil)))) (by decide +kernel)
private theorem p60920113 : Nat.Prime 60920113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 2), (17, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p617 .nil))))) (by decide +kernel)
private theorem p5482810171 : Nat.Prime 5482810171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (60920113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p60920113 .nil)))) (by decide +kernel)
private theorem row18510 : Covered 18510 18511 :=
  one (certified_pair (j:=18510) (d:=57) p5482810057 p5482810171 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p228475097 : Nat.Prime 228475097 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (223, 1), (1543, 1)]) (.cons p2 (.cons p83 (.cons p223 (.cons p1543 .nil)))) (by decide +kernel)
private theorem p1370850583 : Nat.Prime 1370850583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (228475097, 1)]) (.cons p2 (.cons p3 (.cons p228475097 .nil))) (by decide +kernel)
private theorem p5483402333 : Nat.Prime 5483402333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1370850583, 1)]) (.cons p2 (.cons p1370850583 .nil)) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p103813 : Nat.Prime 103813 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (41, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p211 .nil)))) (by decide +kernel)
private theorem p2741701331 : Nat.Prime 2741701331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (139, 1), (103813, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p139 (.cons p103813 .nil))))) (by decide +kernel)
private theorem p5483402663 : Nat.Prime 5483402663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2741701331, 1)]) (.cons p2 (.cons p2741701331 .nil)) (by decide +kernel)
private theorem row18511 : Covered 18511 18512 :=
  one (certified_pair (j:=18511) (d:=165) p5483402333 p5483402663 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p626599 : Nat.Prime 626599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (4973, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4973 .nil)))) (by decide +kernel)
private theorem p5483994449 : Nat.Prime 5483994449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (547, 1), (626599, 1)]) (.cons p2 (.cons p547 (.cons p626599 .nil))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p28817 : Nat.Prime 28817 :=
  certified_prime (a:=3) (f:=[(2, 4), (1801, 1)]) (.cons p2 (.cons p1801 .nil)) (by decide +kernel)
private theorem p1095047 : Nat.Prime 1095047 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (28817, 1)]) (.cons p2 (.cons p19 (.cons p28817 .nil))) (by decide +kernel)
private theorem p2741997689 : Nat.Prime 2741997689 :=
  certified_prime (a:=3) (f:=[(2, 3), (313, 1), (1095047, 1)]) (.cons p2 (.cons p313 (.cons p1095047 .nil))) (by decide +kernel)
private theorem p5483995379 : Nat.Prime 5483995379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2741997689, 1)]) (.cons p2 (.cons p2741997689 .nil)) (by decide +kernel)
private theorem row18512 : Covered 18512 18513 :=
  one (certified_pair (j:=18512) (d:=465) p5483994449 p5483995379 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p412127 : Nat.Prime 412127 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (13, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5484586117 : Nat.Prime 5484586117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1109, 1), (412127, 1)]) (.cons p2 (.cons p3 (.cons p1109 (.cons p412127 .nil)))) (by decide +kernel)
private theorem p272053 : Nat.Prime 272053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p229 .nil)))) (by decide +kernel)
private theorem p43528481 : Nat.Prime 43528481 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (272053, 1)]) (.cons p2 (.cons p5 (.cons p272053 .nil))) (by decide +kernel)
private theorem p5484588607 : Nat.Prime 5484588607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (43528481, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43528481 .nil)))) (by decide +kernel)
private theorem row18513 : Covered 18513 18514 :=
  one (certified_pair (j:=18513) (d:=1245) p5484586117 p5484588607 (by decide +kernel))
private theorem p97021 : Nat.Prime 97021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p5485179257 : Nat.Prime 5485179257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (191, 1), (97021, 1)]) (.cons p2 (.cons p37 (.cons p191 (.cons p97021 .nil)))) (by decide +kernel)
private theorem p23827 : Nat.Prime 23827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p381233 : Nat.Prime 381233 :=
  certified_prime (a:=3) (f:=[(2, 4), (23827, 1)]) (.cons p2 (.cons p23827 .nil)) (by decide +kernel)
private theorem p249326383 : Nat.Prime 249326383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (109, 1), (381233, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p381233 .nil)))) (by decide +kernel)
private theorem p5485180427 : Nat.Prime 5485180427 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (249326383, 1)]) (.cons p2 (.cons p11 (.cons p249326383 .nil))) (by decide +kernel)
private theorem row18514 : Covered 18514 18515 :=
  one (certified_pair (j:=18514) (d:=585) p5485179257 p5485180427 (by decide +kernel))
private theorem p264553 : Nat.Prime 264553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p151 .nil)))) (by decide +kernel)
private theorem p4232849 : Nat.Prime 4232849 :=
  certified_prime (a:=3) (f:=[(2, 4), (264553, 1)]) (.cons p2 (.cons p264553 .nil)) (by decide +kernel)
private theorem p1371443077 : Nat.Prime 1371443077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (4232849, 1)]) (.cons p2 (.cons p3 (.cons p4232849 .nil))) (by decide +kernel)
private theorem p5485772309 : Nat.Prime 5485772309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1371443077, 1)]) (.cons p2 (.cons p1371443077 .nil)) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p12917 : Nat.Prime 12917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3229, 1)]) (.cons p2 (.cons p3229 .nil)) (by decide +kernel)
private theorem p5485772399 : Nat.Prime 5485772399 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (12491, 1), (12917, 1)]) (.cons p2 (.cons p17 (.cons p12491 (.cons p12917 .nil)))) (by decide +kernel)
private theorem row18515 : Covered 18515 18516 :=
  one (certified_pair (j:=18515) (d:=45) p5485772309 p5485772399 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p78233 : Nat.Prime 78233 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p156467 : Nat.Prime 156467 :=
  certified_prime (a:=2) (f:=[(2, 1), (78233, 1)]) (.cons p2 (.cons p78233 .nil)) (by decide +kernel)
private theorem p938803 : Nat.Prime 938803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (156467, 1)]) (.cons p2 (.cons p3 (.cons p156467 .nil))) (by decide +kernel)
private theorem p5486364733 : Nat.Prime 5486364733 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (487, 1), (938803, 1)]) (.cons p2 (.cons p3 (.cons p487 (.cons p938803 .nil)))) (by decide +kernel)
private theorem p30593 : Nat.Prime 30593 :=
  certified_prime (a:=3) (f:=[(2, 7), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p5486365063 : Nat.Prime 5486365063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 7), (41, 1), (30593, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p30593 .nil)))) (by decide +kernel)
private theorem row18516 : Covered 18516 18517 :=
  one (certified_pair (j:=18516) (d:=165) p5486364733 p5486365063 (by decide +kernel))
private theorem p172981 : Nat.Prime 172981 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5486957321 : Nat.Prime 5486957321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (61, 1), (172981, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 (.cons p172981 .nil))))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p1317713 : Nat.Prime 1317713 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (7487, 1)]) (.cons p2 (.cons p11 (.cons p7487 .nil))) (by decide +kernel)
private theorem p7906279 : Nat.Prime 7906279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1317713, 1)]) (.cons p2 (.cons p3 (.cons p1317713 .nil))) (by decide +kernel)
private theorem p5486957627 : Nat.Prime 5486957627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (347, 1), (7906279, 1)]) (.cons p2 (.cons p347 (.cons p7906279 .nil))) (by decide +kernel)
private theorem row18517 : Covered 18517 18518 :=
  one (certified_pair (j:=18517) (d:=153) p5486957321 p5486957627 (by decide +kernel))
private theorem p101501 : Nat.Prime 101501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2743775033 : Nat.Prime 2743775033 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (109, 1), (101501, 1)]) (.cons p2 (.cons p31 (.cons p109 (.cons p101501 .nil)))) (by decide +kernel)
private theorem p5487550067 : Nat.Prime 5487550067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2743775033, 1)]) (.cons p2 (.cons p2743775033 .nil)) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p129277 : Nat.Prime 129277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5487550097 : Nat.Prime 5487550097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (379, 1), (129277, 1)]) (.cons p2 (.cons p7 (.cons p379 (.cons p129277 .nil)))) (by decide +kernel)
private theorem row18518 : Covered 18518 18519 :=
  one (certified_pair (j:=18518) (d:=15) p5487550067 p5487550097 (by decide +kernel))
private theorem p457345171 : Nat.Prime 457345171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (31, 1), (101, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p101 (.cons p541 .nil)))))) (by decide +kernel)
private theorem p5488142053 : Nat.Prime 5488142053 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (457345171, 1)]) (.cons p2 (.cons p3 (.cons p457345171 .nil))) (by decide +kernel)
private theorem p5488143391 : Nat.Prime 5488143391 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (23, 1), (199, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p199 (.cons p4441 .nil)))))) (by decide +kernel)
private theorem row18519 : Covered 18519 18520 :=
  one (certified_pair (j:=18519) (d:=669) p5488142053 p5488143391 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p43721 : Nat.Prime 43721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p1093 .nil))) (by decide +kernel)
private theorem p5488734341 : Nat.Prime 5488734341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (6277, 1), (43721, 1)]) (.cons p2 (.cons p5 (.cons p6277 (.cons p43721 .nil)))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5488736447 : Nat.Prime 5488736447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (61, 1), (661, 1), (2347, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p661 (.cons p2347 .nil))))) (by decide +kernel)
private theorem row18520 : Covered 18520 18521 :=
  one (certified_pair (j:=18520) (d:=1053) p5488734341 p5488736447 (by decide +kernel))
private theorem p120889 : Nat.Prime 120889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p31189363 : Nat.Prime 31189363 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (43, 1), (120889, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p120889 .nil)))) (by decide +kernel)
private theorem p124757453 : Nat.Prime 124757453 :=
  certified_prime (a:=2) (f:=[(2, 2), (31189363, 1)]) (.cons p2 (.cons p31189363 .nil)) (by decide +kernel)
private theorem p5489327933 : Nat.Prime 5489327933 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (124757453, 1)]) (.cons p2 (.cons p11 (.cons p124757453 .nil))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p28879 : Nat.Prime 28879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p4813 .nil))) (by decide +kernel)
private theorem p693097 : Nat.Prime 693097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (28879, 1)]) (.cons p2 (.cons p3 (.cons p28879 .nil))) (by decide +kernel)
private theorem p249514921 : Nat.Prime 249514921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (693097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p693097 .nil)))) (by decide +kernel)
private theorem p5489328263 : Nat.Prime 5489328263 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (11, 1), (249514921, 1)]) (.cons p2 (.cons p11 (.cons p249514921 .nil))) (by decide +kernel)
private theorem row18521 : Covered 18521 18522 :=
  one (certified_pair (j:=18521) (d:=165) p5489327933 p5489328263 (by decide +kernel))
private theorem p783379 : Nat.Prime 783379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (89, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p163 .nil)))) (by decide +kernel)
private theorem p228746669 : Nat.Prime 228746669 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (783379, 1)]) (.cons p2 (.cons p73 (.cons p783379 .nil))) (by decide +kernel)
private theorem p5489920057 : Nat.Prime 5489920057 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (228746669, 1)]) (.cons p2 (.cons p3 (.cons p228746669 .nil))) (by decide +kernel)
private theorem p23291 : Nat.Prime 23291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p137 .nil)))) (by decide +kernel)
private theorem p5489921611 : Nat.Prime 5489921611 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 5), (5, 1), (97, 1), (23291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p23291 .nil))))) (by decide +kernel)
private theorem row18522 : Covered 18522 18523 :=
  one (certified_pair (j:=18522) (d:=777) p5489920057 p5489921611 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p5490513023 : Nat.Prime 5490513023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (47, 1), (127, 1), (193, 1), (2383, 1)]) (.cons p2 (.cons p47 (.cons p127 (.cons p193 (.cons p2383 .nil))))) (by decide +kernel)
private theorem p34693 : Nat.Prime 34693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5490514181 : Nat.Prime 5490514181 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (41, 1), (193, 1), (34693, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p193 (.cons p34693 .nil))))) (by decide +kernel)
private theorem row18523 : Covered 18523 18524 :=
  one (certified_pair (j:=18523) (d:=579) p5490513023 p5490514181 (by decide +kernel))
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p1290203 : Nat.Prime 1290203 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (8837, 1)]) (.cons p2 (.cons p73 (.cons p8837 .nil))) (by decide +kernel)
private theorem p2580407 : Nat.Prime 2580407 :=
  certified_prime (a:=5) (f:=[(2, 1), (1290203, 1)]) (.cons p2 (.cons p1290203 .nil)) (by decide +kernel)
private theorem p20643257 : Nat.Prime 20643257 :=
  certified_prime (a:=3) (f:=[(2, 3), (2580407, 1)]) (.cons p2 (.cons p2580407 .nil)) (by decide +kernel)
private theorem p5491106363 : Nat.Prime 5491106363 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (20643257, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p20643257 .nil)))) (by decide +kernel)
private theorem p137277661 : Nat.Prime 137277661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (19, 1), (59, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p59 (.cons p157 .nil))))))) (by decide +kernel)
private theorem p5491106441 : Nat.Prime 5491106441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (137277661, 1)]) (.cons p2 (.cons p5 (.cons p137277661 .nil))) (by decide +kernel)
private theorem row18524 : Covered 18524 18525 :=
  one (certified_pair (j:=18524) (d:=39) p5491106363 p5491106441 (by decide +kernel))
private theorem p50849 : Nat.Prime 50849 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p227 .nil))) (by decide +kernel)
private theorem p915283 : Nat.Prime 915283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (50849, 1)]) (.cons p2 (.cons p3 (.cons p50849 .nil))) (by decide +kernel)
private theorem p9152831 : Nat.Prime 9152831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (915283, 1)]) (.cons p2 (.cons p5 (.cons p915283 .nil))) (by decide +kernel)
private theorem p5491698601 : Nat.Prime 5491698601 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 3), (3, 1), (5, 2), (9152831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9152831 .nil)))) (by decide +kernel)
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p64271 : Nat.Prime 64271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6427, 1)]) (.cons p2 (.cons p5 (.cons p6427 .nil))) (by decide +kernel)
private theorem p5491699867 : Nat.Prime 5491699867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (101, 1), (64271, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p101 (.cons p64271 .nil))))) (by decide +kernel)
private theorem row18525 : Covered 18525 18526 :=
  one (certified_pair (j:=18525) (d:=633) p5491698601 p5491699867 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p119851 : Nat.Prime 119851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p5492291927 : Nat.Prime 5492291927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (2083, 1), (119851, 1)]) (.cons p2 (.cons p11 (.cons p2083 (.cons p119851 .nil)))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5492292269 : Nat.Prime 5492292269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (41, 1), (53, 1), (83, 1), (331, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p53 (.cons p83 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row18526 : Covered 18526 18527 :=
  one (certified_pair (j:=18526) (d:=171) p5492291927 p5492292269 (by decide +kernel))
private theorem p16831 : Nat.Prime 16831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p100987 : Nat.Prime 100987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (16831, 1)]) (.cons p2 (.cons p3 (.cons p16831 .nil))) (by decide +kernel)
private theorem p2746442453 : Nat.Prime 2746442453 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (523, 1), (100987, 1)]) (.cons p2 (.cons p13 (.cons p523 (.cons p100987 .nil)))) (by decide +kernel)
private theorem p5492884907 : Nat.Prime 5492884907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2746442453, 1)]) (.cons p2 (.cons p2746442453 .nil)) (by decide +kernel)
private theorem p395741 : Nat.Prime 395741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p421 .nil)))) (by decide +kernel)
private theorem p5492885081 : Nat.Prime 5492885081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (347, 1), (395741, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p395741 .nil)))) (by decide +kernel)
private theorem row18527 : Covered 18527 18528 :=
  one (certified_pair (j:=18527) (d:=87) p5492884907 p5492885081 (by decide +kernel))
private theorem p430861 : Nat.Prime 430861 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (43, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p167 .nil))))) (by decide +kernel)
private theorem p5493477751 : Nat.Prime 5493477751 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (17, 1), (430861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p430861 .nil))))) (by decide +kernel)
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p1430593 : Nat.Prime 1430593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7451, 1)]) (.cons p2 (.cons p3 (.cons p7451 .nil))) (by decide +kernel)
private theorem p5722373 : Nat.Prime 5722373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1430593, 1)]) (.cons p2 (.cons p1430593 .nil)) (by decide +kernel)
private theorem p457789841 : Nat.Prime 457789841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (5722373, 1)]) (.cons p2 (.cons p5 (.cons p5722373 .nil))) (by decide +kernel)
private theorem p5493478093 : Nat.Prime 5493478093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (457789841, 1)]) (.cons p2 (.cons p3 (.cons p457789841 .nil))) (by decide +kernel)
private theorem row18528 : Covered 18528 18529 :=
  one (certified_pair (j:=18528) (d:=171) p5493477751 p5493478093 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12829 : Nat.Prime 12829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p5494070567 : Nat.Prime 5494070567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (233, 1), (919, 1), (12829, 1)]) (.cons p2 (.cons p233 (.cons p919 (.cons p12829 .nil)))) (by decide +kernel)
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p170327 : Nat.Prime 170327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (6551, 1)]) (.cons p2 (.cons p13 (.cons p6551 .nil))) (by decide +kernel)
private theorem p2384579 : Nat.Prime 2384579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (170327, 1)]) (.cons p2 (.cons p7 (.cons p170327 .nil))) (by decide +kernel)
private theorem p4769159 : Nat.Prime 4769159 :=
  certified_prime (a:=13) (f:=[(2, 1), (2384579, 1)]) (.cons p2 (.cons p2384579 .nil)) (by decide +kernel)
private theorem p228919633 : Nat.Prime 228919633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (4769159, 1)]) (.cons p2 (.cons p3 (.cons p4769159 .nil))) (by decide +kernel)
private theorem p1373517799 : Nat.Prime 1373517799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (228919633, 1)]) (.cons p2 (.cons p3 (.cons p228919633 .nil))) (by decide +kernel)
private theorem p5494071197 : Nat.Prime 5494071197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1373517799, 1)]) (.cons p2 (.cons p1373517799 .nil)) (by decide +kernel)
private theorem row18529 : Covered 18529 18530 :=
  one (certified_pair (j:=18529) (d:=315) p5494070567 p5494071197 (by decide +kernel))
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p44249 : Nat.Prime 44249 :=
  certified_prime (a:=3) (f:=[(2, 3), (5531, 1)]) (.cons p2 (.cons p5531 .nil)) (by decide +kernel)
private theorem p1373665957 : Nat.Prime 1373665957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (199, 1), (44249, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p199 (.cons p44249 .nil))))) (by decide +kernel)
private theorem p5494663829 : Nat.Prime 5494663829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1373665957, 1)]) (.cons p2 (.cons p1373665957 .nil)) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p938617 : Nat.Prime 938617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p151 .nil))))) (by decide +kernel)
private theorem p5494663919 : Nat.Prime 5494663919 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (2927, 1), (938617, 1)]) (.cons p2 (.cons p2927 (.cons p938617 .nil))) (by decide +kernel)
private theorem row18530 : Covered 18530 18531 :=
  one (certified_pair (j:=18530) (d:=45) p5494663829 p5494663919 (by decide +kernel))
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p5495256583 : Nat.Prime 5495256583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (2131, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p2131 (.cons p3943 .nil))))) (by decide +kernel)
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p66071 : Nat.Prime 66071 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (6607, 1)]) (.cons p2 (.cons p5 (.cons p6607 .nil))) (by decide +kernel)
private theorem p5495257213 : Nat.Prime 5495257213 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (239, 1), (66071, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p239 (.cons p66071 .nil))))) (by decide +kernel)
private theorem row18531 : Covered 18531 18532 :=
  one (certified_pair (j:=18531) (d:=315) p5495256583 p5495257213 (by decide +kernel))
private theorem p18539 : Nat.Prime 18539 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p21468163 : Nat.Prime 21468163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (193, 1), (18539, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p18539 .nil)))) (by decide +kernel)
private theorem p5495849729 : Nat.Prime 5495849729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (21468163, 1)]) (.cons p2 (.cons p21468163 .nil)) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p30196979 : Nat.Prime 30196979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1117, 1), (1931, 1)]) (.cons p2 (.cons p7 (.cons p1117 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p5495850179 : Nat.Prime 5495850179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (30196979, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p30196979 .nil)))) (by decide +kernel)
private theorem row18532 : Covered 18532 18533 :=
  one (certified_pair (j:=18532) (d:=225) p5495849729 p5495850179 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p25969 : Nat.Prime 25969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p5496442727 : Nat.Prime 5496442727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (97, 1), (1091, 1), (25969, 1)]) (.cons p2 (.cons p97 (.cons p1091 (.cons p25969 .nil)))) (by decide +kernel)
private theorem p1709093 : Nat.Prime 1709093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (31, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p179 .nil))))) (by decide +kernel)
private theorem p20509117 : Nat.Prime 20509117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1709093, 1)]) (.cons p2 (.cons p3 (.cons p1709093 .nil))) (by decide +kernel)
private theorem p5496443357 : Nat.Prime 5496443357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (20509117, 1)]) (.cons p2 (.cons p67 (.cons p20509117 .nil))) (by decide +kernel)
private theorem row18533 : Covered 18533 18534 :=
  one (certified_pair (j:=18533) (d:=315) p5496442727 p5496443357 (by decide +kernel))
private theorem p25449241 : Nat.Prime 25449241 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p71 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p5497036057 : Nat.Prime 5497036057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (25449241, 1)]) (.cons p2 (.cons p3 (.cons p25449241 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p13127 : Nat.Prime 13127 :=
  certified_prime (a:=5) (f:=[(2, 1), (6563, 1)]) (.cons p2 (.cons p6563 .nil)) (by decide +kernel)
private theorem p5497036267 : Nat.Prime 5497036267 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (983, 1), (13127, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p983 (.cons p13127 .nil))))) (by decide +kernel)
private theorem row18534 : Covered 18534 18535 :=
  one (certified_pair (j:=18534) (d:=105) p5497036057 p5497036267 (by decide +kernel))
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p182101 : Nat.Prime 182101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 .nil)))) (by decide +kernel)
private theorem p5497629191 : Nat.Prime 5497629191 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (3019, 1), (182101, 1)]) (.cons p2 (.cons p5 (.cons p3019 (.cons p182101 .nil)))) (by decide +kernel)
private theorem p673399 : Nat.Prime 673399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p179 .nil))))) (by decide +kernel)
private theorem p5497629437 : Nat.Prime 5497629437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (157, 1), (673399, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p673399 .nil)))) (by decide +kernel)
private theorem row18535 : Covered 18535 18536 :=
  one (certified_pair (j:=18535) (d:=123) p5497629191 p5497629437 (by decide +kernel))
private theorem p45497 : Nat.Prime 45497 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p5498221457 : Nat.Prime 5498221457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (83, 1), (45497, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 (.cons p45497 .nil))))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p161712457 : Nat.Prime 161712457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1571, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p1571 (.cons p4289 .nil)))) (by decide +kernel)
private theorem p5498223539 : Nat.Prime 5498223539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (161712457, 1)]) (.cons p2 (.cons p17 (.cons p161712457 .nil))) (by decide +kernel)
private theorem row18536 : Covered 18536 18537 :=
  one (certified_pair (j:=18536) (d:=1041) p5498221457 p5498223539 (by decide +kernel))
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p5498815411 : Nat.Prime 5498815411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (11, 1), (17, 1), (12101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p12101 .nil)))))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p110899 : Nat.Prime 110899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p101 .nil)))) (by decide +kernel)
private theorem p5498816017 : Nat.Prime 5498816017 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (1033, 1), (110899, 1)]) (.cons p2 (.cons p3 (.cons p1033 (.cons p110899 .nil)))) (by decide +kernel)
private theorem row18537 : Covered 18537 18538 :=
  one (certified_pair (j:=18537) (d:=303) p5498815411 p5498816017 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2089441 : Nat.Prime 2089441 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p5499408713 : Nat.Prime 5499408713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (47, 1), (2089441, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p2089441 .nil)))) (by decide +kernel)
private theorem p28944259 : Nat.Prime 28944259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 2), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p5499409211 : Nat.Prime 5499409211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (28944259, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p28944259 .nil)))) (by decide +kernel)
private theorem row18538 : Covered 18538 18539 :=
  one (certified_pair (j:=18538) (d:=249) p5499408713 p5499409211 (by decide +kernel))
private theorem p10513 : Nat.Prime 10513 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p261581 : Nat.Prime 261581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p5500002107 : Nat.Prime 5500002107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10513, 1), (261581, 1)]) (.cons p2 (.cons p10513 (.cons p261581 .nil))) (by decide +kernel)
private theorem p1453489 : Nat.Prime 1453489 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (107, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p283 .nil)))) (by decide +kernel)
private theorem p5500002377 : Nat.Prime 5500002377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (43, 1), (1453489, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p1453489 .nil)))) (by decide +kernel)
private theorem row18539 : Covered 18539 18540 :=
  one (certified_pair (j:=18539) (d:=135) p5500002107 p5500002377 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p530843 : Nat.Prime 530843 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (1201, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p5500595167 : Nat.Prime 5500595167 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (157, 1), (530843, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p157 (.cons p530843 .nil))))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p12473 : Nat.Prime 12473 :=
  certified_prime (a:=3) (f:=[(2, 3), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p1870951 : Nat.Prime 1870951 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (12473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12473 .nil)))) (by decide +kernel)
private theorem p5500595941 : Nat.Prime 5500595941 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (1870951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1870951 .nil))))) (by decide +kernel)
private theorem row18540 : Covered 18540 18541 :=
  one (certified_pair (j:=18540) (d:=387) p5500595167 p5500595941 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p74340389 : Nat.Prime 74340389 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (19, 1), (163, 1), (353, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p163 (.cons p353 .nil))))) (by decide +kernel)
private theorem p5501188787 : Nat.Prime 5501188787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (74340389, 1)]) (.cons p2 (.cons p37 (.cons p74340389 .nil))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p5501189009 : Nat.Prime 5501189009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (37, 1), (373, 1), (3559, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p373 (.cons p3559 .nil))))) (by decide +kernel)
private theorem row18541 : Covered 18541 18542 :=
  one (certified_pair (j:=18541) (d:=111) p5501188787 p5501189009 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p5501782079 : Nat.Prime 5501782079 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (13, 1), (373, 1), (691, 1), (821, 1)]) (.cons p2 (.cons p13 (.cons p373 (.cons p691 (.cons p821 .nil))))) (by decide +kernel)
private theorem p44851 : Nat.Prime 44851 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p5501782469 : Nat.Prime 5501782469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (337, 1), (44851, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p337 (.cons p44851 .nil))))) (by decide +kernel)
private theorem row18542 : Covered 18542 18543 :=
  one (certified_pair (j:=18542) (d:=195) p5501782079 p5501782469 (by decide +kernel))
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5502375607 : Nat.Prime 5502375607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (23, 1), (83, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 (.cons p83 (.cons p5279 .nil))))))) (by decide +kernel)
private theorem p1005551 : Nat.Prime 1005551 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (7, 1), (13, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p8044409 : Nat.Prime 8044409 :=
  certified_prime (a:=3) (f:=[(2, 3), (1005551, 1)]) (.cons p2 (.cons p1005551 .nil)) (by decide +kernel)
private theorem p5502375757 : Nat.Prime 5502375757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (8044409, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p8044409 .nil)))) (by decide +kernel)
private theorem row18543 : Covered 18543 18544 :=
  one (certified_pair (j:=18543) (d:=75) p5502375607 p5502375757 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p5502968957 : Nat.Prime 5502968957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (659, 1), (1009, 1), (2069, 1)]) (.cons p2 (.cons p659 (.cons p1009 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p24917 : Nat.Prime 24917 :=
  certified_prime (a:=2) (f:=[(2, 2), (6229, 1)]) (.cons p2 (.cons p6229 .nil)) (by decide +kernel)
private theorem p55213 : Nat.Prime 55213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2751484643 : Nat.Prime 2751484643 :=
  certified_prime (a:=2) (f:=[(2, 1), (24917, 1), (55213, 1)]) (.cons p2 (.cons p24917 (.cons p55213 .nil))) (by decide +kernel)
private theorem p5502969287 : Nat.Prime 5502969287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2751484643, 1)]) (.cons p2 (.cons p2751484643 .nil)) (by decide +kernel)
private theorem row18544 : Covered 18544 18545 :=
  one (certified_pair (j:=18544) (d:=165) p5502968957 p5502969287 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p16882091 : Nat.Prime 16882091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (53, 2), (601, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p601 .nil)))) (by decide +kernel)
private theorem p5503561667 : Nat.Prime 5503561667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (163, 1), (16882091, 1)]) (.cons p2 (.cons p163 (.cons p16882091 .nil))) (by decide +kernel)
private theorem p5503563521 : Nat.Prime 5503563521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (5, 1), (7, 1), (13, 1), (37, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p37 (.cons p1277 .nil)))))) (by decide +kernel)
private theorem row18545 : Covered 18545 18546 :=
  one (certified_pair (j:=18545) (d:=927) p5503561667 p5503563521 (by decide +kernel))
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p140269 : Nat.Prime 140269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11689, 1)]) (.cons p2 (.cons p3 (.cons p11689 .nil))) (by decide +kernel)
private theorem p152893211 : Nat.Prime 152893211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (109, 1), (140269, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p140269 .nil)))) (by decide +kernel)
private theorem p5504155597 : Nat.Prime 5504155597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (152893211, 1)]) (.cons p2 (.cons p3 (.cons p152893211 .nil))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p862991 : Nat.Prime 862991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (211, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p409 .nil)))) (by decide +kernel)
private theorem p5504156599 : Nat.Prime 5504156599 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1063, 1), (862991, 1)]) (.cons p2 (.cons p3 (.cons p1063 (.cons p862991 .nil)))) (by decide +kernel)
private theorem row18546 : Covered 18546 18547 :=
  one (certified_pair (j:=18546) (d:=501) p5504155597 p5504156599 (by decide +kernel))
private theorem p314917 : Nat.Prime 314917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p163 .nil))))) (by decide +kernel)
private theorem p14486183 : Nat.Prime 14486183 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (314917, 1)]) (.cons p2 (.cons p23 (.cons p314917 .nil))) (by decide +kernel)
private theorem p5504749541 : Nat.Prime 5504749541 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (19, 1), (14486183, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p14486183 .nil)))) (by decide +kernel)
private theorem p194267 : Nat.Prime 194267 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (709, 1)]) (.cons p2 (.cons p137 (.cons p709 .nil))) (by decide +kernel)
private theorem p393196409 : Nat.Prime 393196409 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (23, 1), (194267, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p194267 .nil)))) (by decide +kernel)
private theorem p5504749727 : Nat.Prime 5504749727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (393196409, 1)]) (.cons p2 (.cons p7 (.cons p393196409 .nil))) (by decide +kernel)
private theorem row18547 : Covered 18547 18548 :=
  one (certified_pair (j:=18547) (d:=93) p5504749541 p5504749727 (by decide +kernel))
private theorem p18553 : Nat.Prime 18553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p62560717 : Nat.Prime 62560717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (281, 1), (18553, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p18553 .nil)))) (by decide +kernel)
private theorem p5505343097 : Nat.Prime 5505343097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (62560717, 1)]) (.cons p2 (.cons p11 (.cons p62560717 .nil))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p1266761 : Nat.Prime 1266761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (2879, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p5505343307 : Nat.Prime 5505343307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (53, 1), (1266761, 1)]) (.cons p2 (.cons p41 (.cons p53 (.cons p1266761 .nil)))) (by decide +kernel)
private theorem row18548 : Covered 18548 18549 :=
  one (certified_pair (j:=18548) (d:=105) p5505343097 p5505343307 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p817147 : Nat.Prime 817147 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4127 .nil)))) (by decide +kernel)
private theorem p5505936487 : Nat.Prime 5505936487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (1123, 1), (817147, 1)]) (.cons p2 (.cons p3 (.cons p1123 (.cons p817147 .nil)))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6037211 : Nat.Prime 6037211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 2), (2089, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p12074423 : Nat.Prime 12074423 :=
  certified_prime (a:=5) (f:=[(2, 1), (6037211, 1)]) (.cons p2 (.cons p6037211 .nil)) (by decide +kernel)
private theorem p24148847 : Nat.Prime 24148847 :=
  certified_prime (a:=5) (f:=[(2, 1), (12074423, 1)]) (.cons p2 (.cons p12074423 .nil)) (by decide +kernel)
private theorem p5505937117 : Nat.Prime 5505937117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (24148847, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p24148847 .nil)))) (by decide +kernel)
private theorem row18549 : Covered 18549 18550 :=
  one (certified_pair (j:=18549) (d:=315) p5505936487 p5505937117 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p14490869 : Nat.Prime 14490869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (17, 1), (4349, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p4349 .nil)))) (by decide +kernel)
private theorem p5506530221 : Nat.Prime 5506530221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (14490869, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p14490869 .nil)))) (by decide +kernel)
private theorem p12743 : Nat.Prime 12743 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p216061 : Nat.Prime 216061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p277 .nil))))) (by decide +kernel)
private theorem p5506530647 : Nat.Prime 5506530647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (12743, 1), (216061, 1)]) (.cons p2 (.cons p12743 (.cons p216061 .nil))) (by decide +kernel)
private theorem row18550 : Covered 18550 18551 :=
  one (certified_pair (j:=18550) (d:=213) p5506530221 p5506530647 (by decide +kernel))
private theorem p4159459 : Nat.Prime 4159459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (23, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p197 .nil))))) (by decide +kernel)
private theorem p5507123717 : Nat.Prime 5507123717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (331, 1), (4159459, 1)]) (.cons p2 (.cons p331 (.cons p4159459 .nil))) (by decide +kernel)
private theorem p32143 : Nat.Prime 32143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p487 .nil)))) (by decide +kernel)
private theorem p2753562239 : Nat.Prime 2753562239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (211, 1), (32143, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p211 (.cons p32143 .nil))))) (by decide +kernel)
private theorem p5507124479 : Nat.Prime 5507124479 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (2753562239, 1)]) (.cons p2 (.cons p2753562239 .nil)) (by decide +kernel)
private theorem row18551 : Covered 18551 18552 :=
  one (certified_pair (j:=18551) (d:=381) p5507123717 p5507124479 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p183590591 : Nat.Prime 183590591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (283, 1), (2237, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p283 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p5507717731 : Nat.Prime 5507717731 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (183590591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p183590591 .nil)))) (by decide +kernel)
private theorem p95461 : Nat.Prime 95461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p5507717857 : Nat.Prime 5507717857 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (601, 1), (95461, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p95461 .nil)))) (by decide +kernel)
private theorem row18552 : Covered 18552 18553 :=
  one (certified_pair (j:=18552) (d:=63) p5507717731 p5507717857 (by decide +kernel))
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p201209 : Nat.Prime 201209 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3593, 1)]) (.cons p2 (.cons p7 (.cons p3593 .nil))) (by decide +kernel)
private theorem p402419 : Nat.Prime 402419 :=
  certified_prime (a:=2) (f:=[(2, 1), (201209, 1)]) (.cons p2 (.cons p201209 .nil)) (by decide +kernel)
private theorem p5508311273 : Nat.Prime 5508311273 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (29, 1), (59, 1), (402419, 1)]) (.cons p2 (.cons p29 (.cons p59 (.cons p402419 .nil)))) (by decide +kernel)
private theorem p17863 : Nat.Prime 17863 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p229 .nil)))) (by decide +kernel)
private theorem p71453 : Nat.Prime 71453 :=
  certified_prime (a:=2) (f:=[(2, 2), (17863, 1)]) (.cons p2 (.cons p17863 .nil)) (by decide +kernel)
private theorem p5508311771 : Nat.Prime 5508311771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (593, 1), (71453, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p593 (.cons p71453 .nil))))) (by decide +kernel)
private theorem row18553 : Covered 18553 18554 :=
  one (certified_pair (j:=18553) (d:=249) p5508311273 p5508311771 (by decide +kernel))
private theorem p33479 : Nat.Prime 33479 :=
  certified_prime (a:=17) (f:=[(2, 1), (19, 1), (881, 1)]) (.cons p2 (.cons p19 (.cons p881 .nil))) (by decide +kernel)
private theorem p2075699 : Nat.Prime 2075699 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (33479, 1)]) (.cons p2 (.cons p31 (.cons p33479 .nil))) (by decide +kernel)
private theorem p5508905147 : Nat.Prime 5508905147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1327, 1), (2075699, 1)]) (.cons p2 (.cons p1327 (.cons p2075699 .nil))) (by decide +kernel)
private theorem p774593 : Nat.Prime 774593 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5508905417 : Nat.Prime 5508905417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (127, 1), (774593, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p774593 .nil)))) (by decide +kernel)
private theorem row18554 : Covered 18554 18555 :=
  one (certified_pair (j:=18554) (d:=135) p5508905147 p5508905417 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p36277 : Nat.Prime 36277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p3023 .nil))) (by decide +kernel)
private theorem p145109 : Nat.Prime 145109 :=
  certified_prime (a:=2) (f:=[(2, 2), (36277, 1)]) (.cons p2 (.cons p36277 .nil)) (by decide +kernel)
private theorem p65589269 : Nat.Prime 65589269 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (145109, 1)]) (.cons p2 (.cons p113 (.cons p145109 .nil))) (by decide +kernel)
private theorem p5509498597 : Nat.Prime 5509498597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (65589269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p65589269 .nil)))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p5509499551 : Nat.Prime 5509499551 :=
  certified_prime_with_fuel (fuel:=33) (a:=30) (f:=[(2, 1), (3, 1), (5, 2), (107, 1), (229, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p229 (.cons p1499 .nil)))))) (by decide +kernel)
private theorem row18555 : Covered 18555 18556 :=
  one (certified_pair (j:=18555) (d:=477) p5509498597 p5509499551 (by decide +kernel))
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p5510092733 : Nat.Prime 5510092733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (317, 1), (701, 1), (6199, 1)]) (.cons p2 (.cons p317 (.cons p701 (.cons p6199 .nil)))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5510093063 : Nat.Prime 5510093063 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (19, 1), (89, 1), (251, 1), (6491, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p251 (.cons p6491 .nil))))) (by decide +kernel)
private theorem row18556 : Covered 18556 18557 :=
  one (certified_pair (j:=18556) (d:=165) p5510092733 p5510093063 (by decide +kernel))
private theorem p114553 : Nat.Prime 114553 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5510686619 : Nat.Prime 5510686619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (67, 1), (359, 1), (114553, 1)]) (.cons p2 (.cons p67 (.cons p359 (.cons p114553 .nil)))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5510686889 : Nat.Prime 5510686889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (1493, 1), (3469, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1493 (.cons p3469 .nil))))) (by decide +kernel)
private theorem row18557 : Covered 18557 18558 :=
  one (certified_pair (j:=18557) (d:=135) p5510686619 p5510686889 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p91854673 : Nat.Prime 91854673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (17, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p1237 .nil)))))) (by decide +kernel)
private theorem p5511280381 : Nat.Prime 5511280381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (91854673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p91854673 .nil)))) (by decide +kernel)
private theorem p918546817 : Nat.Prime 918546817 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (11, 2), (53, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p373 .nil))))) (by decide +kernel)
private theorem p5511280903 : Nat.Prime 5511280903 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (3, 1), (918546817, 1)]) (.cons p2 (.cons p3 (.cons p918546817 .nil))) (by decide +kernel)
private theorem row18558 : Covered 18558 18559 :=
  one (certified_pair (j:=18558) (d:=261) p5511280381 p5511280903 (by decide +kernel))
private theorem p5511874391 : Nat.Prime 5511874391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (937, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p937 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p15142513 : Nat.Prime 15142513 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (17, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p5511874733 : Nat.Prime 5511874733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (15142513, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p15142513 .nil)))) (by decide +kernel)
private theorem row18559 : Covered 18559 18560 :=
  one (certified_pair (j:=18559) (d:=171) p5511874391 p5511874733 (by decide +kernel))
private theorem p73973 : Nat.Prime 73973 :=
  certified_prime (a:=2) (f:=[(2, 2), (18493, 1)]) (.cons p2 (.cons p18493 .nil)) (by decide +kernel)
private theorem p119836261 : Nat.Prime 119836261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (5, 1), (73973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73973 .nil)))) (by decide +kernel)
private theorem p5512468007 : Nat.Prime 5512468007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (119836261, 1)]) (.cons p2 (.cons p23 (.cons p119836261 .nil))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p109331 : Nat.Prime 109331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5512469021 : Nat.Prime 5512469021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (2521, 1), (109331, 1)]) (.cons p2 (.cons p5 (.cons p2521 (.cons p109331 .nil)))) (by decide +kernel)
private theorem row18560 : Covered 18560 18561 :=
  one (certified_pair (j:=18560) (d:=507) p5512468007 p5512469021 (by decide +kernel))
private theorem p181303 : Nat.Prime 181303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p67 .nil))))) (by decide +kernel)
private theorem p131263373 : Nat.Prime 131263373 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (181303, 1)]) (.cons p2 (.cons p181 (.cons p181303 .nil))) (by decide +kernel)
private theorem p5513061667 : Nat.Prime 5513061667 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131263373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131263373 .nil)))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p5513063329 : Nat.Prime 5513063329 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 2), (29, 1), (233, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p233 (.cons p2833 .nil))))) (by decide +kernel)
private theorem row18561 : Covered 18561 18562 :=
  one (certified_pair (j:=18561) (d:=831) p5513061667 p5513063329 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p52181 : Nat.Prime 52181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2609, 1)]) (.cons p2 (.cons p5 (.cons p2609 .nil))) (by decide +kernel)
private theorem p1669793 : Nat.Prime 1669793 :=
  certified_prime (a:=3) (f:=[(2, 5), (52181, 1)]) (.cons p2 (.cons p52181 .nil)) (by decide +kernel)
private theorem p5513656487 : Nat.Prime 5513656487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (127, 1), (1669793, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p1669793 .nil)))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p101503 : Nat.Prime 101503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5639, 1)]) (.cons p2 (.cons p3 (.cons p5639 .nil))) (by decide +kernel)
private theorem p406013 : Nat.Prime 406013 :=
  certified_prime (a:=2) (f:=[(2, 2), (101503, 1)]) (.cons p2 (.cons p101503 .nil)) (by decide +kernel)
private theorem p5513656541 : Nat.Prime 5513656541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (97, 1), (406013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p406013 .nil))))) (by decide +kernel)
private theorem row18562 : Covered 18562 18563 :=
  one (certified_pair (j:=18562) (d:=27) p5513656487 p5513656541 (by decide +kernel))
private theorem p250647751 : Nat.Prime 250647751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 3), (71, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p523 .nil))))) (by decide +kernel)
private theorem p5514250523 : Nat.Prime 5514250523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (250647751, 1)]) (.cons p2 (.cons p11 (.cons p250647751 .nil))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p5514250601 : Nat.Prime 5514250601 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 2), (37, 1), (397, 1), (1877, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p397 (.cons p1877 .nil))))) (by decide +kernel)
private theorem row18563 : Covered 18563 18564 :=
  one (certified_pair (j:=18563) (d:=39) p5514250523 p5514250601 (by decide +kernel))
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p522239 : Nat.Prime 522239 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (11353, 1)]) (.cons p2 (.cons p23 (.cons p11353 .nil))) (by decide +kernel)
private theorem p41779121 : Nat.Prime 41779121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (522239, 1)]) (.cons p2 (.cons p5 (.cons p522239 .nil))) (by decide +kernel)
private theorem p5514843973 : Nat.Prime 5514843973 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41779121, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41779121 .nil)))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p5514845311 : Nat.Prime 5514845311 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (13, 1), (439, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p439 (.cons p1193 .nil)))))) (by decide +kernel)
private theorem row18564 : Covered 18564 18565 :=
  one (certified_pair (j:=18564) (d:=669) p5514843973 p5514845311 (by decide +kernel))
private theorem p5515438751 : Nat.Prime 5515438751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 4), (19, 1), (263, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p263 (.cons p883 .nil))))) (by decide +kernel)
private theorem p5515438757 : Nat.Prime 5515438757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 2), (523, 2)]) (.cons p2 (.cons p71 (.cons p523 .nil))) (by decide +kernel)
private theorem row18565 : Covered 18565 18566 :=
  one (certified_pair (j:=18565) (d:=3) p5515438751 p5515438757 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p5516031977 : Nat.Prime 5516031977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (739, 1), (10253, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p739 (.cons p10253 .nil))))) (by decide +kernel)
private theorem p2758016909 : Nat.Prime 2758016909 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (593, 1), (11987, 1)]) (.cons p2 (.cons p97 (.cons p593 (.cons p11987 .nil)))) (by decide +kernel)
private theorem p5516033819 : Nat.Prime 5516033819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2758016909, 1)]) (.cons p2 (.cons p2758016909 .nil)) (by decide +kernel)
private theorem row18566 : Covered 18566 18567 :=
  one (certified_pair (j:=18566) (d:=921) p5516031977 p5516033819 (by decide +kernel))
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p131348263 : Nat.Prime 131348263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (113, 1), (8423, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p113 (.cons p8423 .nil))))) (by decide +kernel)
private theorem p5516627047 : Nat.Prime 5516627047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131348263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131348263 .nil)))) (by decide +kernel)
private theorem p383099 : Nat.Prime 383099 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (37, 1), (167, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p167 .nil)))) (by decide +kernel)
private theorem p4597189 : Nat.Prime 4597189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (383099, 1)]) (.cons p2 (.cons p3 (.cons p383099 .nil))) (by decide +kernel)
private theorem p18388757 : Nat.Prime 18388757 :=
  certified_prime (a:=2) (f:=[(2, 2), (4597189, 1)]) (.cons p2 (.cons p4597189 .nil)) (by decide +kernel)
private theorem p5516627101 : Nat.Prime 5516627101 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (18388757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18388757 .nil)))) (by decide +kernel)
private theorem row18567 : Covered 18567 18568 :=
  one (certified_pair (j:=18567) (d:=27) p5516627047 p5516627101 (by decide +kernel))
private theorem p2276081 : Nat.Prime 2276081 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (23, 1), (1237, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p27312973 : Nat.Prime 27312973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2276081, 1)]) (.cons p2 (.cons p3 (.cons p2276081 .nil))) (by decide +kernel)
private theorem p5517220547 : Nat.Prime 5517220547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (27312973, 1)]) (.cons p2 (.cons p101 (.cons p27312973 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p25919 : Nat.Prime 25919 :=
  certified_prime (a:=11) (f:=[(2, 1), (12959, 1)]) (.cons p2 (.cons p12959 .nil)) (by decide +kernel)
private theorem p5517222017 : Nat.Prime 5517222017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (1663, 1), (25919, 1)]) (.cons p2 (.cons p1663 (.cons p25919 .nil))) (by decide +kernel)
private theorem row18568 : Covered 18568 18569 :=
  one (certified_pair (j:=18568) (d:=735) p5517220547 p5517222017 (by decide +kernel))
private theorem p13451 : Nat.Prime 13451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p5517815417 : Nat.Prime 5517815417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (1091, 1), (13451, 1)]) (.cons p2 (.cons p47 (.cons p1091 (.cons p13451 .nil)))) (by decide +kernel)
private theorem p2758907813 : Nat.Prime 2758907813 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (173, 1), (277, 1), (389, 1)]) (.cons p2 (.cons p37 (.cons p173 (.cons p277 (.cons p389 .nil))))) (by decide +kernel)
private theorem p5517815627 : Nat.Prime 5517815627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2758907813, 1)]) (.cons p2 (.cons p2758907813 .nil)) (by decide +kernel)
private theorem row18569 : Covered 18569 18570 :=
  one (certified_pair (j:=18569) (d:=105) p5517815417 p5517815627 (by decide +kernel))
private theorem p147299 : Nat.Prime 147299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (1567, 1)]) (.cons p2 (.cons p47 (.cons p1567 .nil))) (by decide +kernel)
private theorem p459867479 : Nat.Prime 459867479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (223, 1), (147299, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p147299 .nil)))) (by decide +kernel)
private theorem p5518409749 : Nat.Prime 5518409749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (459867479, 1)]) (.cons p2 (.cons p3 (.cons p459867479 .nil))) (by decide +kernel)
private theorem p5895737 : Nat.Prime 5895737 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (17, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p563 .nil))))) (by decide +kernel)
private theorem p919734973 : Nat.Prime 919734973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (5895737, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5895737 .nil)))) (by decide +kernel)
private theorem p5518409839 : Nat.Prime 5518409839 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (919734973, 1)]) (.cons p2 (.cons p3 (.cons p919734973 .nil))) (by decide +kernel)
private theorem row18570 : Covered 18570 18571 :=
  one (certified_pair (j:=18570) (d:=45) p5518409749 p5518409839 (by decide +kernel))
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p31583 : Nat.Prime 31583 :=
  certified_prime (a:=5) (f:=[(2, 1), (15791, 1)]) (.cons p2 (.cons p15791 .nil)) (by decide +kernel)
private theorem p5519002919 : Nat.Prime 5519002919 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (13, 2), (47, 1), (31583, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p47 (.cons p31583 .nil))))) (by decide +kernel)
private theorem p6863 : Nat.Prime 6863 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p18900703 : Nat.Prime 18900703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (17, 1), (6863, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p6863 .nil)))) (by decide +kernel)
private theorem p5519005277 : Nat.Prime 5519005277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (18900703, 1)]) (.cons p2 (.cons p73 (.cons p18900703 .nil))) (by decide +kernel)
private theorem row18571 : Covered 18571 18572 :=
  one (certified_pair (j:=18571) (d:=1179) p5519002919 p5519005277 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p110339 : Nat.Prime 110339 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (1283, 1)]) (.cons p2 (.cons p43 (.cons p1283 .nil))) (by decide +kernel)
private theorem p5519598137 : Nat.Prime 5519598137 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (13, 2), (37, 1), (110339, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p110339 .nil)))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2874791 : Nat.Prime 2874791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (71, 1), (4049, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p4049 .nil)))) (by decide +kernel)
private theorem p551959873 : Nat.Prime 551959873 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (2874791, 1)]) (.cons p2 (.cons p3 (.cons p2874791 .nil))) (by decide +kernel)
private theorem p5519598731 : Nat.Prime 5519598731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (551959873, 1)]) (.cons p2 (.cons p5 (.cons p551959873 .nil))) (by decide +kernel)
private theorem row18572 : Covered 18572 18573 :=
  one (certified_pair (j:=18572) (d:=297) p5519598137 p5519598731 (by decide +kernel))
private theorem p92003213 : Nat.Prime 92003213 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (547, 1), (6007, 1)]) (.cons p2 (.cons p7 (.cons p547 (.cons p6007 .nil)))) (by decide +kernel)
private theorem p5520192781 : Nat.Prime 5520192781 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (92003213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p92003213 .nil)))) (by decide +kernel)
private theorem p115771 : Nat.Prime 115771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p227 .nil))))) (by decide +kernel)
private theorem p5520192823 : Nat.Prime 5520192823 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (883, 1), (115771, 1)]) (.cons p2 (.cons p3 (.cons p883 (.cons p115771 .nil)))) (by decide +kernel)
private theorem row18573 : Covered 18573 18574 :=
  one (certified_pair (j:=18573) (d:=21) p5520192781 p5520192823 (by decide +kernel))
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5520786503 : Nat.Prime 5520786503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (37, 1), (229, 1), (4231, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 (.cons p229 (.cons p4231 .nil)))))) (by decide +kernel)
private theorem p176383 : Nat.Prime 176383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p239 .nil)))) (by decide +kernel)
private theorem p5520787901 : Nat.Prime 5520787901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (313, 1), (176383, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p176383 .nil)))) (by decide +kernel)
private theorem row18574 : Covered 18574 18575 :=
  one (certified_pair (j:=18574) (d:=699) p5520786503 p5520787901 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p11599541 : Nat.Prime 11599541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (337, 1), (1721, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p5521381517 : Nat.Prime 5521381517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (11599541, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p11599541 .nil)))) (by decide +kernel)
private theorem p21277 : Nat.Prime 21277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p22085527 : Nat.Prime 22085527 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (173, 1), (21277, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p21277 .nil)))) (by decide +kernel)
private theorem p5521381751 : Nat.Prime 5521381751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (22085527, 1)]) (.cons p2 (.cons p5 (.cons p22085527 .nil))) (by decide +kernel)
private theorem row18575 : Covered 18575 18576 :=
  one (certified_pair (j:=18575) (d:=117) p5521381517 p5521381751 (by decide +kernel))
private theorem p1851769 : Nat.Prime 1851769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (8573, 1)]) (.cons p2 (.cons p3 (.cons p8573 .nil))) (by decide +kernel)
private theorem p5521975159 : Nat.Prime 5521975159 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (1851769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p1851769 .nil))))) (by decide +kernel)
private theorem p20759 : Nat.Prime 20759 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p97 (.cons p107 .nil))) (by decide +kernel)
private theorem p5521977037 : Nat.Prime 5521977037 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 4), (821, 1), (20759, 1)]) (.cons p2 (.cons p3 (.cons p821 (.cons p20759 .nil)))) (by decide +kernel)
private theorem row18576 : Covered 18576 18577 :=
  one (certified_pair (j:=18576) (d:=939) p5521975159 p5521977037 (by decide +kernel))
private theorem p16651 : Nat.Prime 16651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p165833 : Nat.Prime 165833 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1091, 1)]) (.cons p2 (.cons p19 (.cons p1091 .nil))) (by decide +kernel)
private theorem p5522570567 : Nat.Prime 5522570567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (16651, 1), (165833, 1)]) (.cons p2 (.cons p16651 (.cons p165833 .nil))) (by decide +kernel)
private theorem p15313 : Nat.Prime 15313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p61253 : Nat.Prime 61253 :=
  certified_prime (a:=2) (f:=[(2, 2), (15313, 1)]) (.cons p2 (.cons p15313 .nil)) (by decide +kernel)
private theorem p39446933 : Nat.Prime 39446933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (61253, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p61253 .nil)))) (by decide +kernel)
private theorem p5522570621 : Nat.Prime 5522570621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (39446933, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p39446933 .nil)))) (by decide +kernel)
private theorem row18577 : Covered 18577 18578 :=
  one (certified_pair (j:=18577) (d:=27) p5522570567 p5522570621 (by decide +kernel))
private theorem p449989 : Nat.Prime 449989 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p487 .nil))))) (by decide +kernel)
private theorem p5523164987 : Nat.Prime 5523164987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (19, 2), (449989, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p449989 .nil)))) (by decide +kernel)
private theorem p19553 : Nat.Prime 19553 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p39107 : Nat.Prime 39107 :=
  certified_prime (a:=2) (f:=[(2, 1), (19553, 1)]) (.cons p2 (.cons p19553 .nil)) (by decide +kernel)
private theorem p1016783 : Nat.Prime 1016783 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (39107, 1)]) (.cons p2 (.cons p13 (.cons p39107 .nil))) (by decide +kernel)
private theorem p5523165257 : Nat.Prime 5523165257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (97, 1), (1016783, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p1016783 .nil)))) (by decide +kernel)
private theorem row18578 : Covered 18578 18579 :=
  one (certified_pair (j:=18578) (d:=135) p5523164987 p5523165257 (by decide +kernel))
private theorem p146317 : Nat.Prime 146317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p137 .nil)))) (by decide +kernel)
private theorem p41846663 : Nat.Prime 41846663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (146317, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p146317 .nil)))) (by decide +kernel)
private theorem p5523759517 : Nat.Prime 5523759517 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (41846663, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41846663 .nil)))) (by decide +kernel)
private theorem p344417 : Nat.Prime 344417 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (229, 1)]) (.cons p2 (.cons p47 (.cons p229 .nil))) (by decide +kernel)
private theorem p5523759847 : Nat.Prime 5523759847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 6), (11, 1), (344417, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p344417 .nil)))) (by decide +kernel)
private theorem row18579 : Covered 18579 18580 :=
  one (certified_pair (j:=18579) (d:=165) p5523759517 p5523759847 (by decide +kernel))
private theorem p5524353689 : Nat.Prime 5524353689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (1031, 1), (13669, 1)]) (.cons p2 (.cons p7 (.cons p1031 (.cons p13669 .nil)))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p283097 : Nat.Prime 283097 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3217, 1)]) (.cons p2 (.cons p11 (.cons p3217 .nil))) (by decide +kernel)
private theorem p5524354859 : Nat.Prime 5524354859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (887, 1), (283097, 1)]) (.cons p2 (.cons p11 (.cons p887 (.cons p283097 .nil)))) (by decide +kernel)
private theorem row18580 : Covered 18580 18581 :=
  one (certified_pair (j:=18580) (d:=585) p5524353689 p5524354859 (by decide +kernel))
private theorem p16661 : Nat.Prime 16661 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p199933 : Nat.Prime 199933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (16661, 1)]) (.cons p2 (.cons p3 (.cons p16661 .nil))) (by decide +kernel)
private theorem p5524948523 : Nat.Prime 5524948523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (337, 1), (199933, 1)]) (.cons p2 (.cons p41 (.cons p337 (.cons p199933 .nil)))) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p5524949273 : Nat.Prime 5524949273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (59, 1), (109, 1), (6317, 1)]) (.cons p2 (.cons p17 (.cons p59 (.cons p109 (.cons p6317 .nil))))) (by decide +kernel)
private theorem row18581 : Covered 18581 18582 :=
  one (certified_pair (j:=18581) (d:=375) p5524948523 p5524949273 (by decide +kernel))
private theorem p7699 : Nat.Prime 7699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p5481689 : Nat.Prime 5481689 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (7699, 1)]) (.cons p2 (.cons p89 (.cons p7699 .nil))) (by decide +kernel)
private theorem p230230939 : Nat.Prime 230230939 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (5481689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5481689 .nil)))) (by decide +kernel)
private theorem p5525542537 : Nat.Prime 5525542537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (230230939, 1)]) (.cons p2 (.cons p3 (.cons p230230939 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p38923 : Nat.Prime 38923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p155693 : Nat.Prime 155693 :=
  certified_prime (a:=2) (f:=[(2, 2), (38923, 1)]) (.cons p2 (.cons p38923 .nil)) (by decide +kernel)
private theorem p5525544571 : Nat.Prime 5525544571 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 2), (155693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p155693 .nil)))))) (by decide +kernel)
private theorem row18582 : Covered 18582 18583 :=
  one (certified_pair (j:=18582) (d:=1017) p5525542537 p5525544571 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p34631 : Nat.Prime 34631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p3463 .nil))) (by decide +kernel)
private theorem p5526137933 : Nat.Prime 5526137933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (139, 1), (34631, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p139 (.cons p34631 .nil))))) (by decide +kernel)
private theorem p15391 : Nat.Prime 15391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5526138551 : Nat.Prime 5526138551 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (43, 1), (167, 1), (15391, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p167 (.cons p15391 .nil))))) (by decide +kernel)
private theorem row18583 : Covered 18583 18584 :=
  one (certified_pair (j:=18583) (d:=309) p5526137933 p5526138551 (by decide +kernel))
private theorem p1248697 : Nat.Prime 1248697 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (41, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5526732923 : Nat.Prime 5526732923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2213, 1), (1248697, 1)]) (.cons p2 (.cons p2213 (.cons p1248697 .nil))) (by decide +kernel)
private theorem p190577 : Nat.Prime 190577 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (277, 1)]) (.cons p2 (.cons p43 (.cons p277 .nil))) (by decide +kernel)
private theorem p5526733001 : Nat.Prime 5526733001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (29, 1), (190577, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p190577 .nil)))) (by decide +kernel)
private theorem row18584 : Covered 18584 18585 :=
  one (certified_pair (j:=18584) (d:=39) p5526732923 p5526733001 (by decide +kernel))
private theorem p84827 : Nat.Prime 84827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p83 .nil)))) (by decide +kernel)
private theorem p92122123 : Nat.Prime 92122123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (84827, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p84827 .nil)))) (by decide +kernel)
private theorem p5527327381 : Nat.Prime 5527327381 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (92122123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p92122123 .nil)))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p759457 : Nat.Prime 759457 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p5527328047 : Nat.Prime 5527328047 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (1213, 1), (759457, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p759457 .nil)))) (by decide +kernel)
private theorem row18585 : Covered 18585 18586 :=
  one (certified_pair (j:=18585) (d:=333) p5527327381 p5527328047 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p28279 : Nat.Prime 28279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1571, 1)]) (.cons p2 (.cons p3 (.cons p1571 .nil))) (by decide +kernel)
private theorem p5527922363 : Nat.Prime 5527922363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (2273, 1), (28279, 1)]) (.cons p2 (.cons p43 (.cons p2273 (.cons p28279 .nil)))) (by decide +kernel)
private theorem p16759 : Nat.Prime 16759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p41231 : Nat.Prime 41231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5527922633 : Nat.Prime 5527922633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (16759, 1), (41231, 1)]) (.cons p2 (.cons p16759 (.cons p41231 .nil))) (by decide +kernel)
private theorem row18586 : Covered 18586 18587 :=
  one (certified_pair (j:=18586) (d:=135) p5527922363 p5527922633 (by decide +kernel))
private theorem p15795761 : Nat.Prime 15795761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (4201, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p4201 .nil)))) (by decide +kernel)
private theorem p5528516351 : Nat.Prime 5528516351 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (7, 1), (15795761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p15795761 .nil)))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p127703 : Nat.Prime 127703 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (953, 1)]) (.cons p2 (.cons p67 (.cons p953 .nil))) (by decide +kernel)
private theorem p5528518277 : Nat.Prime 5528518277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (79, 1), (137, 1), (127703, 1)]) (.cons p2 (.cons p79 (.cons p137 (.cons p127703 .nil)))) (by decide +kernel)
private theorem row18587 : Covered 18587 18588 :=
  one (certified_pair (j:=18587) (d:=963) p5528516351 p5528518277 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p19319 : Nat.Prime 19319 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (743, 1)]) (.cons p2 (.cons p13 (.cons p743 .nil))) (by decide +kernel)
private theorem p386381 : Nat.Prime 386381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19319, 1)]) (.cons p2 (.cons p5 (.cons p19319 .nil))) (by decide +kernel)
private theorem p5529112111 : Nat.Prime 5529112111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (53, 1), (386381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p386381 .nil))))) (by decide +kernel)
private theorem p1969057 : Nat.Prime 1969057 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (43, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p53 .nil)))) (by decide +kernel)
private theorem p35443027 : Nat.Prime 35443027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1969057, 1)]) (.cons p2 (.cons p3 (.cons p1969057 .nil))) (by decide +kernel)
private theorem p5529112213 : Nat.Prime 5529112213 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (35443027, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p35443027 .nil)))) (by decide +kernel)
private theorem row18588 : Covered 18588 18589 :=
  one (certified_pair (j:=18588) (d:=51) p5529112111 p5529112213 (by decide +kernel))
private theorem p2513503 : Nat.Prime 2513503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (311, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p449 .nil)))) (by decide +kernel)
private theorem p5529706601 : Nat.Prime 5529706601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (2513503, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2513503 .nil)))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p408217 : Nat.Prime 408217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p233 .nil)))) (by decide +kernel)
private theorem p5529707483 : Nat.Prime 5529707483 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (521, 1), (408217, 1)]) (.cons p2 (.cons p13 (.cons p521 (.cons p408217 .nil)))) (by decide +kernel)
private theorem row18589 : Covered 18589 18590 :=
  one (certified_pair (j:=18589) (d:=441) p5529706601 p5529707483 (by decide +kernel))
private theorem p17977 : Nat.Prime 17977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p23837503 : Nat.Prime 23837503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (17977, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p17977 .nil))))) (by decide +kernel)
private theorem p5530300697 : Nat.Prime 5530300697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (23837503, 1)]) (.cons p2 (.cons p29 (.cons p23837503 .nil))) (by decide +kernel)
private theorem p29106859 : Nat.Prime 29106859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p157 .nil))))) (by decide +kernel)
private theorem p5530303211 : Nat.Prime 5530303211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (29106859, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29106859 .nil)))) (by decide +kernel)
private theorem row18590 : Covered 18590 18591 :=
  one (certified_pair (j:=18590) (d:=1257) p5530300697 p5530303211 (by decide +kernel))
private theorem p5530896769 : Nat.Prime 5530896769 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 7), (3, 1), (107, 1), (227, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p227 (.cons p593 .nil))))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p51212009 : Nat.Prime 51212009 :=
  certified_prime (a:=3) (f:=[(2, 3), (1033, 1), (6197, 1)]) (.cons p2 (.cons p1033 (.cons p6197 .nil))) (by decide +kernel)
private theorem p102424019 : Nat.Prime 102424019 :=
  certified_prime (a:=2) (f:=[(2, 1), (51212009, 1)]) (.cons p2 (.cons p51212009 .nil)) (by decide +kernel)
private theorem p5530897027 : Nat.Prime 5530897027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (102424019, 1)]) (.cons p2 (.cons p3 (.cons p102424019 .nil))) (by decide +kernel)
private theorem row18591 : Covered 18591 18592 :=
  one (certified_pair (j:=18591) (d:=129) p5530896769 p5530897027 (by decide +kernel))
private theorem p74749889 : Nat.Prime 74749889 :=
  certified_prime (a:=3) (f:=[(2, 6), (41, 1), (61, 1), (467, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p467 .nil)))) (by decide +kernel)
private theorem p5531491787 : Nat.Prime 5531491787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (74749889, 1)]) (.cons p2 (.cons p37 (.cons p74749889 .nil))) (by decide +kernel)
private theorem p8134547 : Nat.Prime 8134547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (53, 1), (577, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p53 (.cons p577 .nil))))) (by decide +kernel)
private theorem p5531491961 : Nat.Prime 5531491961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (8134547, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p8134547 .nil)))) (by decide +kernel)
private theorem row18592 : Covered 18592 18593 :=
  one (certified_pair (j:=18592) (d:=87) p5531491787 p5531491961 (by decide +kernel))
private theorem p34575533 : Nat.Prime 34575533 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (61, 2), (101, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p101 .nil)))) (by decide +kernel)
private theorem p2766042641 : Nat.Prime 2766042641 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (34575533, 1)]) (.cons p2 (.cons p5 (.cons p34575533 .nil))) (by decide +kernel)
private theorem p5532085283 : Nat.Prime 5532085283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2766042641, 1)]) (.cons p2 (.cons p2766042641 .nil)) (by decide +kernel)
private theorem p356449 : Nat.Prime 356449 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (47, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5532088481 : Nat.Prime 5532088481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (97, 1), (356449, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p356449 .nil)))) (by decide +kernel)
private theorem row18593 : Covered 18593 18594 :=
  one (certified_pair (j:=18593) (d:=1599) p5532085283 p5532088481 (by decide +kernel))
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p5532681757 : Nat.Prime 5532681757 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (701, 1), (5527, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p701 (.cons p5527 .nil)))))) (by decide +kernel)
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p16177433 : Nat.Prime 16177433 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1), (8461, 1)]) (.cons p2 (.cons p239 (.cons p8461 .nil))) (by decide +kernel)
private theorem p5532682087 : Nat.Prime 5532682087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (16177433, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p16177433 .nil)))) (by decide +kernel)
private theorem row18594 : Covered 18594 18595 :=
  one (certified_pair (j:=18594) (d:=165) p5532681757 p5532682087 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5533276817 : Nat.Prime 5533276817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (61, 1), (1789, 1), (3169, 1)]) (.cons p2 (.cons p61 (.cons p1789 (.cons p3169 .nil)))) (by decide +kernel)
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p6666599 : Nat.Prime 6666599 :=
  certified_prime (a:=7) (f:=[(2, 1), (349, 1), (9551, 1)]) (.cons p2 (.cons p349 (.cons p9551 .nil))) (by decide +kernel)
private theorem p5533277171 : Nat.Prime 5533277171 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (83, 1), (6666599, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p6666599 .nil)))) (by decide +kernel)
private theorem row18595 : Covered 18595 18596 :=
  one (certified_pair (j:=18595) (d:=177) p5533276817 p5533277171 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3655133 : Nat.Prime 3655133 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (5407, 1)]) (.cons p2 (.cons p13 (.cons p5407 .nil))) (by decide +kernel)
private theorem p5533871363 : Nat.Prime 5533871363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (757, 1), (3655133, 1)]) (.cons p2 (.cons p757 (.cons p3655133 .nil))) (by decide +kernel)
private theorem p4803709 : Nat.Prime 4803709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (53, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p86466763 : Nat.Prime 86466763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4803709, 1)]) (.cons p2 (.cons p3 (.cons p4803709 .nil))) (by decide +kernel)
private theorem p5533872833 : Nat.Prime 5533872833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (86466763, 1)]) (.cons p2 (.cons p86466763 .nil)) (by decide +kernel)
private theorem row18596 : Covered 18596 18597 :=
  one (certified_pair (j:=18596) (d:=735) p5533871363 p5533872833 (by decide +kernel))
private theorem p562789 : Nat.Prime 562789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p5534467027 : Nat.Prime 5534467027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (149, 1), (562789, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p149 (.cons p562789 .nil))))) (by decide +kernel)
private theorem p5534467441 : Nat.Prime 5534467441 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (433, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p433 (.cons p2803 .nil)))))) (by decide +kernel)
private theorem row18597 : Covered 18597 18598 :=
  one (certified_pair (j:=18597) (d:=207) p5534467027 p5534467441 (by decide +kernel))
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5535062021 : Nat.Prime 5535062021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (691, 1), (5641, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p691 (.cons p5641 .nil))))) (by decide +kernel)
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p93371 : Nat.Prime 93371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9337, 1)]) (.cons p2 (.cons p5 (.cons p9337 .nil))) (by decide +kernel)
private theorem p186743 : Nat.Prime 186743 :=
  certified_prime (a:=5) (f:=[(2, 1), (93371, 1)]) (.cons p2 (.cons p93371 .nil)) (by decide +kernel)
private theorem p21288703 : Nat.Prime 21288703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (186743, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p186743 .nil)))) (by decide +kernel)
private theorem p2767531391 : Nat.Prime 2767531391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (21288703, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p21288703 .nil)))) (by decide +kernel)
private theorem p5535062783 : Nat.Prime 5535062783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2767531391, 1)]) (.cons p2 (.cons p2767531391 .nil)) (by decide +kernel)
private theorem row18598 : Covered 18598 18599 :=
  one (certified_pair (j:=18598) (d:=381) p5535062021 p5535062783 (by decide +kernel))
private theorem p43669 : Nat.Prime 43669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p64368107 : Nat.Prime 64368107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (67, 1), (43669, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p43669 .nil)))) (by decide +kernel)
private theorem p5535657203 : Nat.Prime 5535657203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (64368107, 1)]) (.cons p2 (.cons p43 (.cons p64368107 .nil))) (by decide +kernel)
private theorem p2767829 : Nat.Prime 2767829 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (41, 1), (2411, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p2411 .nil)))) (by decide +kernel)
private theorem p5535658001 : Nat.Prime 5535658001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 3), (2767829, 1)]) (.cons p2 (.cons p5 (.cons p2767829 .nil))) (by decide +kernel)
private theorem row18599 : Covered 18599 18600 :=
  one (certified_pair (j:=18599) (d:=399) p5535657203 p5535658001 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p5536252441 : Nat.Prime 5536252441 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (1867, 1), (8237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1867 (.cons p8237 .nil))))) (by decide +kernel)
private theorem p52579 : Nat.Prime 52579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5536253227 : Nat.Prime 5536253227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (109, 1), (52579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p109 (.cons p52579 .nil)))))) (by decide +kernel)
private theorem row18600 : Covered 18600 18601 :=
  one (certified_pair (j:=18600) (d:=393) p5536252441 p5536253227 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p17976779 : Nat.Prime 17976779 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (211, 1), (1039, 1)]) (.cons p2 (.cons p41 (.cons p211 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p5536847933 : Nat.Prime 5536847933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17976779, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17976779 .nil)))) (by decide +kernel)
private theorem p99871 : Nat.Prime 99871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3329 .nil)))) (by decide +kernel)
private theorem p251674921 : Nat.Prime 251674921 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (99871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p99871 .nil))))) (by decide +kernel)
private theorem p5536848263 : Nat.Prime 5536848263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (251674921, 1)]) (.cons p2 (.cons p11 (.cons p251674921 .nil))) (by decide +kernel)
private theorem row18601 : Covered 18601 18602 :=
  one (certified_pair (j:=18601) (d:=165) p5536847933 p5536848263 (by decide +kernel))
private theorem p44549 : Nat.Prime 44549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2227451 : Nat.Prime 2227451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (44549, 1)]) (.cons p2 (.cons p5 (.cons p44549 .nil))) (by decide +kernel)
private theorem p5537443187 : Nat.Prime 5537443187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (113, 1), (2227451, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p2227451 .nil)))) (by decide +kernel)
private theorem p5537443601 : Nat.Prime 5537443601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (13, 1), (19, 1), (41, 1), (1367, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p41 (.cons p1367 .nil)))))) (by decide +kernel)
private theorem row18602 : Covered 18602 18603 :=
  one (certified_pair (j:=18602) (d:=207) p5537443187 p5537443601 (by decide +kernel))
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p57687901 : Nat.Prime 57687901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (31, 1), (6203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p6203 .nil))))) (by decide +kernel)
private theorem p923006417 : Nat.Prime 923006417 :=
  certified_prime (a:=3) (f:=[(2, 4), (57687901, 1)]) (.cons p2 (.cons p57687901 .nil)) (by decide +kernel)
private theorem p5538038503 : Nat.Prime 5538038503 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (923006417, 1)]) (.cons p2 (.cons p3 (.cons p923006417 .nil))) (by decide +kernel)
private theorem p151561 : Nat.Prime 151561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p421 .nil)))) (by decide +kernel)
private theorem p5538038941 : Nat.Prime 5538038941 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (151561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p151561 .nil)))))) (by decide +kernel)
private theorem row18603 : Covered 18603 18604 :=
  one (certified_pair (j:=18603) (d:=219) p5538038503 p5538038941 (by decide +kernel))
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p8417377 : Nat.Prime 8417377 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2657 .nil)))) (by decide +kernel)
private theorem p5538634067 : Nat.Prime 5538634067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (8417377, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p8417377 .nil)))) (by decide +kernel)
private theorem p73951 : Nat.Prime 73951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5538634097 : Nat.Prime 5538634097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (31, 1), (151, 1), (73951, 1)]) (.cons p2 (.cons p31 (.cons p151 (.cons p73951 .nil)))) (by decide +kernel)
private theorem row18604 : Covered 18604 18605 :=
  one (certified_pair (j:=18604) (d:=15) p5538634067 p5538634097 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p5539229099 : Nat.Prime 5539229099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (157, 1), (1097, 1), (1237, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p1097 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p9293 : Nat.Prime 9293 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (101, 1)]) (.cons p2 (.cons p23 (.cons p101 .nil))) (by decide +kernel)
private theorem p780613 : Nat.Prime 780613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (9293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9293 .nil)))) (by decide +kernel)
private theorem p5539229849 : Nat.Prime 5539229849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (887, 1), (780613, 1)]) (.cons p2 (.cons p887 (.cons p780613 .nil))) (by decide +kernel)
private theorem row18605 : Covered 18605 18606 :=
  one (certified_pair (j:=18605) (d:=375) p5539229099 p5539229849 (by decide +kernel))
private theorem p19644769 : Nat.Prime 19644769 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 4), (11, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p5539824859 : Nat.Prime 5539824859 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 1), (3, 1), (47, 1), (19644769, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p19644769 .nil)))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5539824937 : Nat.Prime 5539824937 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (89, 1), (277, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p277 (.cons p3121 .nil))))) (by decide +kernel)
private theorem row18606 : Covered 18606 18607 :=
  one (certified_pair (j:=18606) (d:=39) p5539824859 p5539824937 (by decide +kernel))
private theorem p10821133 : Nat.Prime 10821133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p173138129 : Nat.Prime 173138129 :=
  certified_prime (a:=3) (f:=[(2, 4), (10821133, 1)]) (.cons p2 (.cons p10821133 .nil)) (by decide +kernel)
private theorem p5540420129 : Nat.Prime 5540420129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (173138129, 1)]) (.cons p2 (.cons p173138129 .nil)) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p2998063 : Nat.Prime 2998063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (193, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p863 .nil)))) (by decide +kernel)
private theorem p35976757 : Nat.Prime 35976757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2998063, 1)]) (.cons p2 (.cons p3 (.cons p2998063 .nil))) (by decide +kernel)
private theorem p5540420579 : Nat.Prime 5540420579 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (35976757, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p35976757 .nil)))) (by decide +kernel)
private theorem row18607 : Covered 18607 18608 :=
  one (certified_pair (j:=18607) (d:=225) p5540420129 p5540420579 (by decide +kernel))
private theorem p15477697 : Nat.Prime 15477697 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 3), (13, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5541015527 : Nat.Prime 5541015527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (179, 1), (15477697, 1)]) (.cons p2 (.cons p179 (.cons p15477697 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p46471 : Nat.Prime 46471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p5541016157 : Nat.Prime 5541016157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (2293, 1), (46471, 1)]) (.cons p2 (.cons p13 (.cons p2293 (.cons p46471 .nil)))) (by decide +kernel)
private theorem row18608 : Covered 18608 18609 :=
  one (certified_pair (j:=18608) (d:=315) p5541015527 p5541016157 (by decide +kernel))
private theorem p46703 : Nat.Prime 46703 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1229, 1)]) (.cons p2 (.cons p19 (.cons p1229 .nil))) (by decide +kernel)
private theorem p280219 : Nat.Prime 280219 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (46703, 1)]) (.cons p2 (.cons p3 (.cons p46703 .nil))) (by decide +kernel)
private theorem p115450229 : Nat.Prime 115450229 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (280219, 1)]) (.cons p2 (.cons p103 (.cons p280219 .nil))) (by decide +kernel)
private theorem p230900459 : Nat.Prime 230900459 :=
  certified_prime (a:=2) (f:=[(2, 1), (115450229, 1)]) (.cons p2 (.cons p115450229 .nil)) (by decide +kernel)
private theorem p5541611017 : Nat.Prime 5541611017 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (230900459, 1)]) (.cons p2 (.cons p3 (.cons p230900459 .nil))) (by decide +kernel)
private theorem p5541611707 : Nat.Prime 5541611707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (787, 1), (6863, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p787 (.cons p6863 .nil))))) (by decide +kernel)
private theorem row18609 : Covered 18609 18610 :=
  one (certified_pair (j:=18609) (d:=345) p5541611017 p5541611707 (by decide +kernel))
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p5542206851 : Nat.Prime 5542206851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (61, 1), (239, 1), (7603, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p239 (.cons p7603 .nil))))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p20347 : Nat.Prime 20347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p3391 .nil))) (by decide +kernel)
private theorem p569717 : Nat.Prime 569717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (20347, 1)]) (.cons p2 (.cons p7 (.cons p20347 .nil))) (by decide +kernel)
private theorem p5542206977 : Nat.Prime 5542206977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (19, 1), (569717, 1)]) (.cons p2 (.cons p19 (.cons p569717 .nil))) (by decide +kernel)
private theorem row18610 : Covered 18610 18611 :=
  one (certified_pair (j:=18610) (d:=63) p5542206851 p5542206977 (by decide +kernel))
private theorem p8929 : Nat.Prime 8929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p155191 : Nat.Prime 155191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p739 .nil))))) (by decide +kernel)
private theorem p5542801757 : Nat.Prime 5542801757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (8929, 1), (155191, 1)]) (.cons p2 (.cons p8929 (.cons p155191 .nil))) (by decide +kernel)
private theorem p10597 : Nat.Prime 10597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p37361 : Nat.Prime 37361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p467 .nil))) (by decide +kernel)
private theorem p5542803239 : Nat.Prime 5542803239 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (7, 1), (10597, 1), (37361, 1)]) (.cons p2 (.cons p7 (.cons p10597 (.cons p37361 .nil)))) (by decide +kernel)
private theorem row18611 : Covered 18611 18612 :=
  one (certified_pair (j:=18611) (d:=741) p5542801757 p5542803239 (by decide +kernel))
private theorem p326351 : Nat.Prime 326351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (61, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p107 .nil)))) (by decide +kernel)
private theorem p5543398087 : Nat.Prime 5543398087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (149, 1), (326351, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 (.cons p326351 .nil))))) (by decide +kernel)
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p227561 : Nat.Prime 227561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (5689, 1)]) (.cons p2 (.cons p5 (.cons p5689 .nil))) (by decide +kernel)
private theorem p455123 : Nat.Prime 455123 :=
  certified_prime (a:=2) (f:=[(2, 1), (227561, 1)]) (.cons p2 (.cons p227561 .nil)) (by decide +kernel)
private theorem p5543398141 : Nat.Prime 5543398141 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (455123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p455123 .nil)))))) (by decide +kernel)
private theorem row18612 : Covered 18612 18613 :=
  one (certified_pair (j:=18612) (d:=27) p5543398087 p5543398141 (by decide +kernel))
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p5543993183 : Nat.Prime 5543993183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (17, 1), (43, 1), (5953, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p43 (.cons p5953 .nil)))))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p1000721 : Nat.Prime 1000721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (1787, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1787 .nil)))) (by decide +kernel)
private theorem p5543994341 : Nat.Prime 5543994341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (277, 1), (1000721, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p1000721 .nil)))) (by decide +kernel)
private theorem row18613 : Covered 18613 18614 :=
  one (certified_pair (j:=18613) (d:=579) p5543993183 p5543994341 (by decide +kernel))
private theorem p86634199 : Nat.Prime 86634199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (7, 1), (241, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p317 .nil))))) (by decide +kernel)
private theorem p5544588737 : Nat.Prime 5544588737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (86634199, 1)]) (.cons p2 (.cons p86634199 .nil)) (by decide +kernel)
private theorem p5544590147 : Nat.Prime 5544590147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (41, 1), (1123, 1), (3169, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p1123 (.cons p3169 .nil))))) (by decide +kernel)
private theorem row18614 : Covered 18614 18615 :=
  one (certified_pair (j:=18614) (d:=705) p5544588737 p5544590147 (by decide +kernel))
private theorem p9937607 : Nat.Prime 9937607 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (53, 1), (59, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p59 (.cons p227 .nil))))) (by decide +kernel)
private theorem p5545184707 : Nat.Prime 5545184707 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (9937607, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p9937607 .nil)))) (by decide +kernel)
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1155247 : Nat.Prime 1155247 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (31, 1), (6211, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p6211 .nil)))) (by decide +kernel)
private theorem p5545185601 : Nat.Prime 5545185601 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 6), (3, 1), (5, 2), (1155247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1155247 .nil)))) (by decide +kernel)
private theorem row18615 : Covered 18615 18616 :=
  one (certified_pair (j:=18615) (d:=447) p5545184707 p5545185601 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p3017291 : Nat.Prime 3017291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (5693, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p5693 .nil)))) (by decide +kernel)
private theorem p5545780859 : Nat.Prime 5545780859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (919, 1), (3017291, 1)]) (.cons p2 (.cons p919 (.cons p3017291 .nil))) (by decide +kernel)
private theorem p178069 : Nat.Prime 178069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p5545780937 : Nat.Prime 5545780937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (229, 1), (178069, 1)]) (.cons p2 (.cons p17 (.cons p229 (.cons p178069 .nil)))) (by decide +kernel)
private theorem row18616 : Covered 18616 18617 :=
  one (certified_pair (j:=18616) (d:=39) p5545780859 p5545780937 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p26737 : Nat.Prime 26737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p106949 : Nat.Prime 106949 :=
  certified_prime (a:=2) (f:=[(2, 2), (26737, 1)]) (.cons p2 (.cons p26737 .nil)) (by decide +kernel)
private theorem p5546375141 : Nat.Prime 5546375141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (2593, 1), (106949, 1)]) (.cons p2 (.cons p5 (.cons p2593 (.cons p106949 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p89457713 : Nat.Prime 89457713 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (137, 1), (1103, 1)]) (.cons p2 (.cons p37 (.cons p137 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p5546378207 : Nat.Prime 5546378207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (89457713, 1)]) (.cons p2 (.cons p31 (.cons p89457713 .nil))) (by decide +kernel)
private theorem row18617 : Covered 18617 18618 :=
  one (certified_pair (j:=18617) (d:=1533) p5546375141 p5546378207 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p320449 : Nat.Prime 320449 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p1669 .nil))) (by decide +kernel)
private theorem p5546972191 : Nat.Prime 5546972191 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (577, 1), (320449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p577 (.cons p320449 .nil))))) (by decide +kernel)
private theorem p5546972773 : Nat.Prime 5546972773 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (17, 1), (457, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p457 (.cons p601 .nil)))))) (by decide +kernel)
private theorem row18618 : Covered 18618 18619 :=
  one (certified_pair (j:=18618) (d:=291) p5546972191 p5546972773 (by decide +kernel))
private theorem p35837 : Nat.Prime 35837 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p30819821 : Nat.Prime 30819821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (35837, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p35837 .nil)))) (by decide +kernel)
private theorem p554756779 : Nat.Prime 554756779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (30819821, 1)]) (.cons p2 (.cons p3 (.cons p30819821 .nil))) (by decide +kernel)
private theorem p5547567791 : Nat.Prime 5547567791 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 1), (554756779, 1)]) (.cons p2 (.cons p5 (.cons p554756779 .nil))) (by decide +kernel)
private theorem p10427761 : Nat.Prime 10427761 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2069 .nil))))) (by decide +kernel)
private theorem p5547568853 : Nat.Prime 5547568853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (10427761, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p10427761 .nil)))) (by decide +kernel)
private theorem row18619 : Covered 18619 18620 :=
  one (certified_pair (j:=18619) (d:=531) p5547567791 p5547568853 (by decide +kernel))
private theorem p8707 : Nat.Prime 8707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p87071 : Nat.Prime 87071 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (8707, 1)]) (.cons p2 (.cons p5 (.cons p8707 .nil))) (by decide +kernel)
private theorem p554816413 : Nat.Prime 554816413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (59, 1), (87071, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p87071 .nil)))) (by decide +kernel)
private theorem p5548164131 : Nat.Prime 5548164131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (554816413, 1)]) (.cons p2 (.cons p5 (.cons p554816413 .nil))) (by decide +kernel)
private theorem p3688939 : Nat.Prime 3688939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (31, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p601 .nil))))) (by decide +kernel)
private theorem p5548164257 : Nat.Prime 5548164257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (47, 1), (3688939, 1)]) (.cons p2 (.cons p47 (.cons p3688939 .nil))) (by decide +kernel)
private theorem row18620 : Covered 18620 18621 :=
  one (certified_pair (j:=18620) (d:=63) p5548164131 p5548164257 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p48673333 : Nat.Prime 48673333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (277, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p1627 .nil)))) (by decide +kernel)
private theorem p5548759963 : Nat.Prime 5548759963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (48673333, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p48673333 .nil)))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p115657 : Nat.Prime 115657 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (61, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5548760233 : Nat.Prime 5548760233 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (1999, 1), (115657, 1)]) (.cons p2 (.cons p3 (.cons p1999 (.cons p115657 .nil)))) (by decide +kernel)
private theorem row18621 : Covered 18621 18622 :=
  one (certified_pair (j:=18621) (d:=135) p5548759963 p5548760233 (by decide +kernel))
private theorem p2167717 : Nat.Prime 2167717 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (43, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p4201 .nil)))) (by decide +kernel)
private theorem p21677171 : Nat.Prime 21677171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2167717, 1)]) (.cons p2 (.cons p5 (.cons p2167717 .nil))) (by decide +kernel)
private theorem p173417369 : Nat.Prime 173417369 :=
  certified_prime (a:=3) (f:=[(2, 3), (21677171, 1)]) (.cons p2 (.cons p21677171 .nil)) (by decide +kernel)
private theorem p5549355809 : Nat.Prime 5549355809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (173417369, 1)]) (.cons p2 (.cons p173417369 .nil)) (by decide +kernel)
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p404531 : Nat.Prime 404531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (5779, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5779 .nil)))) (by decide +kernel)
private theorem p5549356259 : Nat.Prime 5549356259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 3), (404531, 1)]) (.cons p2 (.cons p19 (.cons p404531 .nil))) (by decide +kernel)
private theorem row18622 : Covered 18622 18623 :=
  one (certified_pair (j:=18622) (d:=225) p5549355809 p5549356259 (by decide +kernel))
private theorem p69709 : Nat.Prime 69709 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p157 .nil)))) (by decide +kernel)
private theorem p2774975873 : Nat.Prime 2774975873 :=
  certified_prime (a:=3) (f:=[(2, 7), (311, 1), (69709, 1)]) (.cons p2 (.cons p311 (.cons p69709 .nil))) (by decide +kernel)
private theorem p5549951747 : Nat.Prime 5549951747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2774975873, 1)]) (.cons p2 (.cons p2774975873 .nil)) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p32503 : Nat.Prime 32503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5417, 1)]) (.cons p2 (.cons p3 (.cons p5417 .nil))) (by decide +kernel)
private theorem p5549952257 : Nat.Prime 5549952257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (23, 1), (29, 1), (32503, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p32503 .nil)))) (by decide +kernel)
private theorem row18623 : Covered 18623 18624 :=
  one (certified_pair (j:=18623) (d:=255) p5549951747 p5549952257 (by decide +kernel))
private theorem p13469 : Nat.Prime 13469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11447 : Nat.Prime 11447 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (97, 1)]) (.cons p2 (.cons p59 (.cons p97 .nil))) (by decide +kernel)
private theorem p68683 : Nat.Prime 68683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11447, 1)]) (.cons p2 (.cons p3 (.cons p11447 .nil))) (by decide +kernel)
private theorem p5550547963 : Nat.Prime 5550547963 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13469, 1), (68683, 1)]) (.cons p2 (.cons p3 (.cons p13469 (.cons p68683 .nil)))) (by decide +kernel)
private theorem p54869 : Nat.Prime 54869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5550548041 : Nat.Prime 5550548041 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (281, 1), (54869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 (.cons p54869 .nil))))) (by decide +kernel)
private theorem row18624 : Covered 18624 18625 :=
  one (certified_pair (j:=18624) (d:=39) p5550547963 p5550548041 (by decide +kernel))
private theorem p19825513 : Nat.Prime 19825513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (6211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p6211 .nil))))) (by decide +kernel)
private theorem p5551143641 : Nat.Prime 5551143641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19825513, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19825513 .nil)))) (by decide +kernel)
private theorem p639091 : Nat.Prime 639091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p5551144427 : Nat.Prime 5551144427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (101, 1), (639091, 1)]) (.cons p2 (.cons p43 (.cons p101 (.cons p639091 .nil)))) (by decide +kernel)
private theorem row18625 : Covered 18625 18626 :=
  one (certified_pair (j:=18625) (d:=393) p5551143641 p5551144427 (by decide +kernel))
private theorem p139267 : Nat.Prime 139267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (2579, 1)]) (.cons p2 (.cons p3 (.cons p2579 .nil))) (by decide +kernel)
private theorem p1387934923 : Nat.Prime 1387934923 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (151, 1), (139267, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 (.cons p139267 .nil))))) (by decide +kernel)
private theorem p5551739693 : Nat.Prime 5551739693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1387934923, 1)]) (.cons p2 (.cons p1387934923 .nil)) (by decide +kernel)
private theorem p16253 : Nat.Prime 16253 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p32507 : Nat.Prime 32507 :=
  certified_prime (a:=2) (f:=[(2, 1), (16253, 1)]) (.cons p2 (.cons p16253 .nil)) (by decide +kernel)
private theorem p5551740503 : Nat.Prime 5551740503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (1109, 1), (32507, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1109 (.cons p32507 .nil))))) (by decide +kernel)
private theorem row18626 : Covered 18626 18627 :=
  one (certified_pair (j:=18626) (d:=405) p5551739693 p5551740503 (by decide +kernel))
private theorem p20564207 : Nat.Prime 20564207 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (41, 1), (101, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p101 (.cons p191 .nil))))) (by decide +kernel)
private theorem p5552335891 : Nat.Prime 5552335891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (20564207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20564207 .nil)))) (by decide +kernel)
private theorem p16524811 : Nat.Prime 16524811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (23, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p887 .nil))))) (by decide +kernel)
private theorem p5552336497 : Nat.Prime 5552336497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (16524811, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16524811 .nil)))) (by decide +kernel)
private theorem row18627 : Covered 18627 18628 :=
  one (certified_pair (j:=18627) (d:=303) p5552335891 p5552336497 (by decide +kernel))
private theorem p440569 : Nat.Prime 440569 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (29, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p211 .nil)))) (by decide +kernel)
private theorem p5552931677 : Nat.Prime 5552931677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (137, 1), (440569, 1)]) (.cons p2 (.cons p23 (.cons p137 (.cons p440569 .nil)))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5552932967 : Nat.Prime 5552932967 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (449, 1), (457, 1), (1933, 1)]) (.cons p2 (.cons p7 (.cons p449 (.cons p457 (.cons p1933 .nil))))) (by decide +kernel)
private theorem row18628 : Covered 18628 18629 :=
  one (certified_pair (j:=18628) (d:=645) p5552931677 p5552932967 (by decide +kernel))
private theorem p45520721 : Nat.Prime 45520721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (29, 1), (2803, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p2803 .nil))))) (by decide +kernel)
private theorem p5553527963 : Nat.Prime 5553527963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (45520721, 1)]) (.cons p2 (.cons p61 (.cons p45520721 .nil))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p10079 : Nat.Prime 10079 :=
  certified_prime (a:=11) (f:=[(2, 1), (5039, 1)]) (.cons p2 (.cons p5039 .nil)) (by decide +kernel)
private theorem p5553529001 : Nat.Prime 5553529001 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 3), (19, 1), (29, 1), (10079, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p10079 .nil))))) (by decide +kernel)
private theorem row18629 : Covered 18629 18630 :=
  one (certified_pair (j:=18629) (d:=519) p5553527963 p5553529001 (by decide +kernel))
private theorem p4305523 : Nat.Prime 4305523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p191 .nil))))) (by decide +kernel)
private theorem p5554124671 : Nat.Prime 5554124671 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (4305523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p4305523 .nil))))) (by decide +kernel)
private theorem p12421 : Nat.Prime 12421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5554124677 : Nat.Prime 5554124677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (12421, 2)]) (.cons p2 (.cons p3 (.cons p12421 .nil))) (by decide +kernel)
private theorem row18630 : Covered 18630 18631 :=
  one (certified_pair (j:=18630) (d:=3) p5554124671 p5554124677 (by decide +kernel))
private theorem p563359 : Nat.Prime 563359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (93893, 1)]) (.cons p2 (.cons p3 (.cons p93893 .nil))) (by decide +kernel)
private theorem p5633591 : Nat.Prime 5633591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (563359, 1)]) (.cons p2 (.cons p5 (.cons p563359 .nil))) (by decide +kernel)
private theorem p5554720727 : Nat.Prime 5554720727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (5633591, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p5633591 .nil)))) (by decide +kernel)
private theorem p28933 : Nat.Prime 28933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p2411 .nil))) (by decide +kernel)
private theorem p115733 : Nat.Prime 115733 :=
  certified_prime (a:=2) (f:=[(2, 2), (28933, 1)]) (.cons p2 (.cons p28933 .nil)) (by decide +kernel)
private theorem p5554721069 : Nat.Prime 5554721069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 2), (71, 1), (115733, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p115733 .nil)))) (by decide +kernel)
private theorem row18631 : Covered 18631 18632 :=
  one (certified_pair (j:=18631) (d:=171) p5554720727 p5554721069 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p5555316257 : Nat.Prime 5555316257 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (7, 1), (67, 1), (139, 1), (2663, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p139 (.cons p2663 .nil))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p197347 : Nat.Prime 197347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p5555318051 : Nat.Prime 5555318051 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (563, 1), (197347, 1)]) (.cons p2 (.cons p5 (.cons p563 (.cons p197347 .nil)))) (by decide +kernel)
private theorem row18632 : Covered 18632 18633 :=
  one (certified_pair (j:=18632) (d:=897) p5555316257 p5555318051 (by decide +kernel))
private theorem p808721 : Nat.Prime 808721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (919, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p919 .nil)))) (by decide +kernel)
private theorem p5555913271 : Nat.Prime 5555913271 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1), (808721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p808721 .nil))))) (by decide +kernel)
private theorem p10111 : Nat.Prime 10111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p5555913613 : Nat.Prime 5555913613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (1579, 1), (10111, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1579 (.cons p10111 .nil))))) (by decide +kernel)
private theorem row18633 : Covered 18633 18634 :=
  one (certified_pair (j:=18633) (d:=171) p5555913271 p5555913613 (by decide +kernel))
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p267551 : Nat.Prime 267551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (5351, 1)]) (.cons p2 (.cons p5 (.cons p5351 .nil))) (by decide +kernel)
private theorem p535103 : Nat.Prime 535103 :=
  certified_prime (a:=5) (f:=[(2, 1), (267551, 1)]) (.cons p2 (.cons p267551 .nil)) (by decide +kernel)
private theorem p126284309 : Nat.Prime 126284309 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (535103, 1)]) (.cons p2 (.cons p59 (.cons p535103 .nil))) (by decide +kernel)
private theorem p5556509597 : Nat.Prime 5556509597 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (126284309, 1)]) (.cons p2 (.cons p11 (.cons p126284309 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p27767 : Nat.Prime 27767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13883, 1)]) (.cons p2 (.cons p13883 .nil)) (by decide +kernel)
private theorem p252568633 : Nat.Prime 252568633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (379, 1), (27767, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p27767 .nil)))) (by decide +kernel)
private theorem p5556509927 : Nat.Prime 5556509927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (252568633, 1)]) (.cons p2 (.cons p11 (.cons p252568633 .nil))) (by decide +kernel)
private theorem row18634 : Covered 18634 18635 :=
  one (certified_pair (j:=18634) (d:=165) p5556509597 p5556509927 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2416133 : Nat.Prime 2416133 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (4409, 1)]) (.cons p2 (.cons p137 (.cons p4409 .nil))) (by decide +kernel)
private theorem p5557105901 : Nat.Prime 5557105901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (23, 1), (2416133, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2416133 .nil)))) (by decide +kernel)
private theorem p8641 : Nat.Prime 8641 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p155539 : Nat.Prime 155539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (8641, 1)]) (.cons p2 (.cons p3 (.cons p8641 .nil))) (by decide +kernel)
private theorem p622157 : Nat.Prime 622157 :=
  certified_prime (a:=2) (f:=[(2, 2), (155539, 1)]) (.cons p2 (.cons p155539 .nil)) (by decide +kernel)
private theorem p2778553163 : Nat.Prime 2778553163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (29, 1), (622157, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p622157 .nil))))) (by decide +kernel)
private theorem p5557106327 : Nat.Prime 5557106327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2778553163, 1)]) (.cons p2 (.cons p2778553163 .nil)) (by decide +kernel)
private theorem row18635 : Covered 18635 18636 :=
  one (certified_pair (j:=18635) (d:=213) p5557105901 p5557106327 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p1771097 : Nat.Prime 1771097 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1), (823, 1)]) (.cons p2 (.cons p269 (.cons p823 .nil))) (by decide +kernel)
private theorem p5557702387 : Nat.Prime 5557702387 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (523, 1), (1771097, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p1771097 .nil)))) (by decide +kernel)
private theorem p277663 : Nat.Prime 277663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p601 .nil))))) (by decide +kernel)
private theorem p5557702609 : Nat.Prime 5557702609 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (139, 1), (277663, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p277663 .nil)))) (by decide +kernel)
private theorem row18636 : Covered 18636 18637 :=
  one (certified_pair (j:=18636) (d:=111) p5557702387 p5557702609 (by decide +kernel))
private theorem p327421 : Nat.Prime 327421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p2779149449 : Nat.Prime 2779149449 :=
  certified_prime (a:=3) (f:=[(2, 3), (1061, 1), (327421, 1)]) (.cons p2 (.cons p1061 (.cons p327421 .nil))) (by decide +kernel)
private theorem p5558298899 : Nat.Prime 5558298899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2779149449, 1)]) (.cons p2 (.cons p2779149449 .nil)) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p5558298929 : Nat.Prime 5558298929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 2), (13, 1), (547, 1), (997, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p547 (.cons p997 .nil))))) (by decide +kernel)
private theorem row18637 : Covered 18637 18638 :=
  one (certified_pair (j:=18637) (d:=15) p5558298899 p5558298929 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p14869 : Nat.Prime 14869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5558894603 : Nat.Prime 5558894603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (107, 1), (1747, 1), (14869, 1)]) (.cons p2 (.cons p107 (.cons p1747 (.cons p14869 .nil)))) (by decide +kernel)
private theorem p7314337 : Nat.Prime 7314337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (109, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p233 .nil)))) (by decide +kernel)
private theorem p5558896121 : Nat.Prime 5558896121 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (7314337, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p7314337 .nil)))) (by decide +kernel)
private theorem row18638 : Covered 18638 18639 :=
  one (certified_pair (j:=18638) (d:=759) p5558894603 p5558896121 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p5559491461 : Nat.Prime 5559491461 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (1061, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1061 (.cons p3797 .nil)))))) (by decide +kernel)
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3721213 : Nat.Prime 3721213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (9397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9397 .nil)))) (by decide +kernel)
private theorem p5559492223 : Nat.Prime 5559492223 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (83, 1), (3721213, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3721213 .nil)))) (by decide +kernel)
private theorem row18639 : Covered 18639 18640 :=
  one (certified_pair (j:=18639) (d:=381) p5559491461 p5559492223 (by decide +kernel))
private theorem p35969 : Nat.Prime 35969 :=
  certified_prime (a:=3) (f:=[(2, 7), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p5560088021 : Nat.Prime 5560088021 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (59, 1), (131, 1), (35969, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p131 (.cons p35969 .nil))))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p1114693 : Nat.Prime 1114693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (4889, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4889 .nil)))) (by decide +kernel)
private theorem p2780044343 : Nat.Prime 2780044343 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (43, 1), (1114693, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p1114693 .nil)))) (by decide +kernel)
private theorem p5560088687 : Nat.Prime 5560088687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2780044343, 1)]) (.cons p2 (.cons p2780044343 .nil)) (by decide +kernel)
private theorem row18640 : Covered 18640 18641 :=
  one (certified_pair (j:=18640) (d:=333) p5560088021 p5560088687 (by decide +kernel))
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p52459291 : Nat.Prime 52459291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 2), (3449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p3449 .nil))))) (by decide +kernel)
private theorem p5560684847 : Nat.Prime 5560684847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (52459291, 1)]) (.cons p2 (.cons p53 (.cons p52459291 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5560684949 : Nat.Prime 5560684949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (2767, 1), (5521, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2767 (.cons p5521 .nil))))) (by decide +kernel)
private theorem row18641 : Covered 18641 18642 :=
  one (certified_pair (j:=18641) (d:=51) p5560684847 p5560684949 (by decide +kernel))
private theorem p1673069 : Nat.Prime 1673069 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (14423, 1)]) (.cons p2 (.cons p29 (.cons p14423 .nil))) (by decide +kernel)
private theorem p5561281357 : Nat.Prime 5561281357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (277, 1), (1673069, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p1673069 .nil)))) (by decide +kernel)
private theorem p5561281591 : Nat.Prime 5561281591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (59, 1), (89, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p59 (.cons p89 (.cons p821 .nil))))))) (by decide +kernel)
private theorem row18642 : Covered 18642 18643 :=
  one (certified_pair (j:=18642) (d:=117) p5561281357 p5561281591 (by decide +kernel))
private theorem p174157 : Nat.Prime 174157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p631 .nil)))) (by decide +kernel)
private theorem p5561877953 : Nat.Prime 5561877953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (499, 1), (174157, 1)]) (.cons p2 (.cons p499 (.cons p174157 .nil))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p79455403 : Nat.Prime 79455403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (83, 1), (4091, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p4091 .nil))))) (by decide +kernel)
private theorem p5561878211 : Nat.Prime 5561878211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (79455403, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79455403 .nil)))) (by decide +kernel)
private theorem row18643 : Covered 18643 18644 :=
  one (certified_pair (j:=18643) (d:=129) p5561877953 p5561878211 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p5562474233 : Nat.Prime 5562474233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (53, 1), (877, 1), (2137, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p877 (.cons p2137 .nil))))) (by decide +kernel)
private theorem p79589 : Nat.Prime 79589 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (197, 1)]) (.cons p2 (.cons p101 (.cons p197 .nil))) (by decide +kernel)
private theorem p5562475211 : Nat.Prime 5562475211 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (241, 1), (79589, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p241 (.cons p79589 .nil))))) (by decide +kernel)
private theorem row18644 : Covered 18644 18645 :=
  one (certified_pair (j:=18644) (d:=489) p5562474233 p5562475211 (by decide +kernel))
private theorem p231794627 : Nat.Prime 231794627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (31, 1), (89, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 (.cons p89 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p5563071049 : Nat.Prime 5563071049 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (231794627, 1)]) (.cons p2 (.cons p3 (.cons p231794627 .nil))) (by decide +kernel)
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p288571 : Nat.Prime 288571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (9619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9619 .nil)))) (by decide +kernel)
private theorem p5563071739 : Nat.Prime 5563071739 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 4), (7, 1), (17, 1), (288571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p288571 .nil))))) (by decide +kernel)
private theorem row18645 : Covered 18645 18646 :=
  one (certified_pair (j:=18645) (d:=345) p5563071049 p5563071739 (by decide +kernel))
private theorem p14843 : Nat.Prime 14843 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (181, 1)]) (.cons p2 (.cons p41 (.cons p181 .nil))) (by decide +kernel)
private theorem p178117 : Nat.Prime 178117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (14843, 1)]) (.cons p2 (.cons p3 (.cons p14843 .nil))) (by decide +kernel)
private theorem p1068703 : Nat.Prime 1068703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (178117, 1)]) (.cons p2 (.cons p3 (.cons p178117 .nil))) (by decide +kernel)
private theorem p5563667819 : Nat.Prime 5563667819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (137, 1), (1068703, 1)]) (.cons p2 (.cons p19 (.cons p137 (.cons p1068703 .nil)))) (by decide +kernel)
private theorem p28541 : Nat.Prime 28541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p1427 .nil))) (by decide +kernel)
private theorem p5563668377 : Nat.Prime 5563668377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (59, 2), (28541, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p28541 .nil)))) (by decide +kernel)
private theorem row18646 : Covered 18646 18647 :=
  one (certified_pair (j:=18646) (d:=279) p5563667819 p5563668377 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p80149 : Nat.Prime 80149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p6679 .nil))) (by decide +kernel)
private theorem p5564264177 : Nat.Prime 5564264177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (4339, 1), (80149, 1)]) (.cons p2 (.cons p4339 (.cons p80149 .nil))) (by decide +kernel)
private theorem p249967 : Nat.Prime 249967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (1543, 1)]) (.cons p2 (.cons p3 (.cons p1543 .nil))) (by decide +kernel)
private theorem p79489507 : Nat.Prime 79489507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (249967, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p249967 .nil)))) (by decide +kernel)
private theorem p5564265491 : Nat.Prime 5564265491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (79489507, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79489507 .nil)))) (by decide +kernel)
private theorem row18647 : Covered 18647 18648 :=
  one (certified_pair (j:=18647) (d:=657) p5564264177 p5564265491 (by decide +kernel))
private theorem p644977 : Nat.Prime 644977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (1493, 1)]) (.cons p2 (.cons p3 (.cons p1493 .nil))) (by decide +kernel)
private theorem p5564861557 : Nat.Prime 5564861557 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (719, 1), (644977, 1)]) (.cons p2 (.cons p3 (.cons p719 (.cons p644977 .nil)))) (by decide +kernel)
private theorem p29918611 : Nat.Prime 29918611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (401, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p401 (.cons p829 .nil))))) (by decide +kernel)
private theorem p5564861647 : Nat.Prime 5564861647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (29918611, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p29918611 .nil)))) (by decide +kernel)
private theorem row18648 : Covered 18648 18649 :=
  one (certified_pair (j:=18648) (d:=45) p5564861557 p5564861647 (by decide +kernel))
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p347841149 : Nat.Prime 347841149 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1097, 1), (4663, 1)]) (.cons p2 (.cons p17 (.cons p1097 (.cons p4663 .nil)))) (by decide +kernel)
private theorem p2782729193 : Nat.Prime 2782729193 :=
  certified_prime (a:=3) (f:=[(2, 3), (347841149, 1)]) (.cons p2 (.cons p347841149 .nil)) (by decide +kernel)
private theorem p5565458387 : Nat.Prime 5565458387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2782729193, 1)]) (.cons p2 (.cons p2782729193 .nil)) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p373621 : Nat.Prime 373621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p479 .nil))))) (by decide +kernel)
private theorem p5565458417 : Nat.Prime 5565458417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (7, 2), (19, 1), (373621, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p373621 .nil)))) (by decide +kernel)
private theorem row18649 : Covered 18649 18650 :=
  one (certified_pair (j:=18649) (d:=15) p5565458387 p5565458417 (by decide +kernel))
private theorem p15994411 : Nat.Prime 15994411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (431, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p431 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p95966467 : Nat.Prime 95966467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15994411, 1)]) (.cons p2 (.cons p3 (.cons p15994411 .nil))) (by decide +kernel)
private theorem p5566055087 : Nat.Prime 5566055087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (95966467, 1)]) (.cons p2 (.cons p29 (.cons p95966467 .nil))) (by decide +kernel)
private theorem p17393923 : Nat.Prime 17393923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (13, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p278302769 : Nat.Prime 278302769 :=
  certified_prime (a:=3) (f:=[(2, 4), (17393923, 1)]) (.cons p2 (.cons p17393923 .nil)) (by decide +kernel)
private theorem p5566055381 : Nat.Prime 5566055381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (278302769, 1)]) (.cons p2 (.cons p5 (.cons p278302769 .nil))) (by decide +kernel)
private theorem row18650 : Covered 18650 18651 :=
  one (certified_pair (j:=18650) (d:=147) p5566055087 p5566055381 (by decide +kernel))
private theorem p9871 : Nat.Prime 9871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p309258431 : Nat.Prime 309258431 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (241, 1), (9871, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p241 (.cons p9871 .nil))))) (by decide +kernel)
private theorem p5566651759 : Nat.Prime 5566651759 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (309258431, 1)]) (.cons p2 (.cons p3 (.cons p309258431 .nil))) (by decide +kernel)
private theorem p10723 : Nat.Prime 10723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p1787 .nil))) (by decide +kernel)
private theorem p43261 : Nat.Prime 43261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 .nil))))) (by decide +kernel)
private theorem p5566652437 : Nat.Prime 5566652437 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (10723, 1), (43261, 1)]) (.cons p2 (.cons p3 (.cons p10723 (.cons p43261 .nil)))) (by decide +kernel)
private theorem row18651 : Covered 18651 18652 :=
  one (certified_pair (j:=18651) (d:=339) p5566651759 p5566652437 (by decide +kernel))
private theorem p66403 : Nat.Prime 66403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p265613 : Nat.Prime 265613 :=
  certified_prime (a:=2) (f:=[(2, 2), (66403, 1)]) (.cons p2 (.cons p66403 .nil)) (by decide +kernel)
private theorem p5567248481 : Nat.Prime 5567248481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (131, 1), (265613, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p265613 .nil)))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p19889 : Nat.Prime 19889 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p30589283 : Nat.Prime 30589283 :=
  certified_prime (a:=2) (f:=[(2, 1), (769, 1), (19889, 1)]) (.cons p2 (.cons p769 (.cons p19889 .nil))) (by decide +kernel)
private theorem p5567249507 : Nat.Prime 5567249507 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (30589283, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p30589283 .nil)))) (by decide +kernel)
private theorem row18652 : Covered 18652 18653 :=
  one (certified_pair (j:=18652) (d:=513) p5567248481 p5567249507 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p6474239 : Nat.Prime 6474239 :=
  certified_prime (a:=7) (f:=[(2, 1), (1597, 1), (2027, 1)]) (.cons p2 (.cons p1597 (.cons p2027 .nil))) (by decide +kernel)
private theorem p5567845541 : Nat.Prime 5567845541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (6474239, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p6474239 .nil)))) (by decide +kernel)
private theorem p121040137 : Nat.Prime 121040137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (17, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p277 .nil))))) (by decide +kernel)
private theorem p5567846303 : Nat.Prime 5567846303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (121040137, 1)]) (.cons p2 (.cons p23 (.cons p121040137 .nil))) (by decide +kernel)
private theorem row18653 : Covered 18653 18654 :=
  one (certified_pair (j:=18653) (d:=381) p5567845541 p5567846303 (by decide +kernel))
private theorem p5568442777 : Nat.Prime 5568442777 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (13, 1), (83, 1), (229, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p229 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p12689 : Nat.Prime 12689 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p61 .nil))) (by decide +kernel)
private theorem p2918471 : Nat.Prime 2918471 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (23, 1), (12689, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p12689 .nil)))) (by decide +kernel)
private theorem p17510827 : Nat.Prime 17510827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2918471, 1)]) (.cons p2 (.cons p3 (.cons p2918471 .nil))) (by decide +kernel)
private theorem p5568442987 : Nat.Prime 5568442987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (17510827, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p17510827 .nil)))) (by decide +kernel)
private theorem row18654 : Covered 18654 18655 :=
  one (certified_pair (j:=18654) (d:=105) p5568442777 p5568442987 (by decide +kernel))
private theorem p5569038707 : Nat.Prime 5569038707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (53, 1), (283, 1), (2411, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p283 (.cons p2411 .nil)))))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p838711 : Nat.Prime 838711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (9319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9319 .nil)))) (by decide +kernel)
private theorem p5569041041 : Nat.Prime 5569041041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (83, 1), (838711, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p838711 .nil)))) (by decide +kernel)
private theorem row18655 : Covered 18655 18656 :=
  one (certified_pair (j:=18655) (d:=1167) p5569038707 p5569041041 (by decide +kernel))
private theorem p305219 : Nat.Prime 305219 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (191, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p191 .nil)))) (by decide +kernel)
private theorem p5569636313 : Nat.Prime 5569636313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (2281, 1), (305219, 1)]) (.cons p2 (.cons p2281 (.cons p305219 .nil))) (by decide +kernel)
private theorem p12658267 : Nat.Prime 12658267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (167, 1), (4211, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p4211 .nil)))) (by decide +kernel)
private theorem p2784818741 : Nat.Prime 2784818741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (12658267, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p12658267 .nil)))) (by decide +kernel)
private theorem p5569637483 : Nat.Prime 5569637483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2784818741, 1)]) (.cons p2 (.cons p2784818741 .nil)) (by decide +kernel)
private theorem row18656 : Covered 18656 18657 :=
  one (certified_pair (j:=18656) (d:=585) p5569636313 p5569637483 (by decide +kernel))
private theorem p351257 : Nat.Prime 351257 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 2), (83, 1)]) (.cons p2 (.cons p23 (.cons p83 .nil))) (by decide +kernel)
private theorem p5570233507 : Nat.Prime 5570233507 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (3, 2), (881, 1), (351257, 1)]) (.cons p2 (.cons p3 (.cons p881 (.cons p351257 .nil)))) (by decide +kernel)
private theorem p14783 : Nat.Prime 14783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p5570234401 : Nat.Prime 5570234401 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 5), (3, 1), (5, 2), (157, 1), (14783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p14783 .nil))))) (by decide +kernel)
private theorem row18657 : Covered 18657 18658 :=
  one (certified_pair (j:=18657) (d:=447) p5570233507 p5570234401 (by decide +kernel))
private theorem p154291 : Nat.Prime 154291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p139 .nil))))) (by decide +kernel)
private theorem p5570830847 : Nat.Prime 5570830847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (2579, 1), (154291, 1)]) (.cons p2 (.cons p7 (.cons p2579 (.cons p154291 .nil)))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p70549 : Nat.Prime 70549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5879, 1)]) (.cons p2 (.cons p3 (.cons p5879 .nil))) (by decide +kernel)
private theorem p5570831237 : Nat.Prime 5570831237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (1039, 1), (70549, 1)]) (.cons p2 (.cons p19 (.cons p1039 (.cons p70549 .nil)))) (by decide +kernel)
private theorem row18658 : Covered 18658 18659 :=
  one (certified_pair (j:=18658) (d:=195) p5570830847 p5570831237 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p30697 : Nat.Prime 30697 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p1279 .nil))) (by decide +kernel)
private theorem p122789 : Nat.Prime 122789 :=
  certified_prime (a:=2) (f:=[(2, 2), (30697, 1)]) (.cons p2 (.cons p30697 .nil)) (by decide +kernel)
private theorem p5571428087 : Nat.Prime 5571428087 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 2), (463, 1), (122789, 1)]) (.cons p2 (.cons p7 (.cons p463 (.cons p122789 .nil)))) (by decide +kernel)
private theorem p5571428237 : Nat.Prime 5571428237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (337, 1), (401, 1), (937, 1)]) (.cons p2 (.cons p11 (.cons p337 (.cons p401 (.cons p937 .nil))))) (by decide +kernel)
private theorem row18659 : Covered 18659 18660 :=
  one (certified_pair (j:=18659) (d:=75) p5571428087 p5571428237 (by decide +kernel))
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p5572025119 : Nat.Prime 5572025119 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (67, 2), (6269, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p6269 .nil))))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5572025509 : Nat.Prime 5572025509 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (1171, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p1171 (.cons p1531 .nil)))))) (by decide +kernel)
private theorem row18660 : Covered 18660 18661 :=
  one (certified_pair (j:=18660) (d:=195) p5572025119 p5572025509 (by decide +kernel))
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p348288901 : Nat.Prime 348288901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (311, 1), (3733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p3733 .nil))))) (by decide +kernel)
private theorem p5572622417 : Nat.Prime 5572622417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (348288901, 1)]) (.cons p2 (.cons p348288901 .nil)) (by decide +kernel)
private theorem p8901953 : Nat.Prime 8901953 :=
  certified_prime (a:=3) (f:=[(2, 6), (367, 1), (379, 1)]) (.cons p2 (.cons p367 (.cons p379 .nil))) (by decide +kernel)
private theorem p5572622579 : Nat.Prime 5572622579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (313, 1), (8901953, 1)]) (.cons p2 (.cons p313 (.cons p8901953 .nil))) (by decide +kernel)
private theorem row18661 : Covered 18661 18662 :=
  one (certified_pair (j:=18661) (d:=81) p5572622417 p5572622579 (by decide +kernel))
private theorem p1185791 : Nat.Prime 1185791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (19, 1), (79, 2)]) (.cons p2 (.cons p5 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5573217701 : Nat.Prime 5573217701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (47, 1), (1185791, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1185791 .nil)))) (by decide +kernel)
private theorem p295693 : Nat.Prime 295693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (41, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p601 .nil)))) (by decide +kernel)
private theorem p89890673 : Nat.Prime 89890673 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (295693, 1)]) (.cons p2 (.cons p19 (.cons p295693 .nil))) (by decide +kernel)
private theorem p5573221727 : Nat.Prime 5573221727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (89890673, 1)]) (.cons p2 (.cons p31 (.cons p89890673 .nil))) (by decide +kernel)
private theorem row18662 : Covered 18662 18663 :=
  one (certified_pair (j:=18662) (d:=2013) p5573217701 p5573221727 (by decide +kernel))
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p309656497 : Nat.Prime 309656497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (61, 1), (6221, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p6221 .nil))))) (by decide +kernel)
private theorem p5573816947 : Nat.Prime 5573816947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (309656497, 1)]) (.cons p2 (.cons p3 (.cons p309656497 .nil))) (by decide +kernel)
private theorem p1276057 : Nat.Prime 1276057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (37, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p479 .nil)))) (by decide +kernel)
private theorem p5573816977 : Nat.Prime 5573816977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (1276057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1276057 .nil))))) (by decide +kernel)
private theorem row18663 : Covered 18663 18664 :=
  one (certified_pair (j:=18663) (d:=15) p5573816947 p5573816977 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p5574413783 : Nat.Prime 5574413783 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (257, 1), (659, 1), (2351, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p659 (.cons p2351 .nil))))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p15877 : Nat.Prime 15877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5574414701 : Nat.Prime 5574414701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (3511, 1), (15877, 1)]) (.cons p2 (.cons p5 (.cons p3511 (.cons p15877 .nil)))) (by decide +kernel)
private theorem row18664 : Covered 18664 18665 :=
  one (certified_pair (j:=18664) (d:=459) p5574413783 p5574414701 (by decide +kernel))
private theorem p416543 : Nat.Prime 416543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29753, 1)]) (.cons p2 (.cons p7 (.cons p29753 .nil))) (by decide +kernel)
private theorem p398215109 : Nat.Prime 398215109 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (416543, 1)]) (.cons p2 (.cons p239 (.cons p416543 .nil))) (by decide +kernel)
private theorem p5575011527 : Nat.Prime 5575011527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (398215109, 1)]) (.cons p2 (.cons p7 (.cons p398215109 .nil))) (by decide +kernel)
private theorem p11279 : Nat.Prime 11279 :=
  certified_prime (a:=7) (f:=[(2, 1), (5639, 1)]) (.cons p2 (.cons p5639 .nil)) (by decide +kernel)
private theorem p203023 : Nat.Prime 203023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11279, 1)]) (.cons p2 (.cons p3 (.cons p11279 .nil))) (by decide +kernel)
private theorem p5575011581 : Nat.Prime 5575011581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (1373, 1), (203023, 1)]) (.cons p2 (.cons p5 (.cons p1373 (.cons p203023 .nil)))) (by decide +kernel)
private theorem row18665 : Covered 18665 18666 :=
  one (certified_pair (j:=18665) (d:=27) p5575011527 p5575011581 (by decide +kernel))
private theorem p322999 : Nat.Prime 322999 :=
  certified_prime (a:=51) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p101 .nil))))) (by decide +kernel)
private theorem p5575608739 : Nat.Prime 5575608739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (137, 1), (322999, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p322999 .nil))))) (by decide +kernel)
private theorem p132299 : Nat.Prime 132299 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2281, 1)]) (.cons p2 (.cons p29 (.cons p2281 .nil))) (by decide +kernel)
private theorem p5575609057 : Nat.Prime 5575609057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (439, 1), (132299, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p132299 .nil)))) (by decide +kernel)
private theorem row18666 : Covered 18666 18667 :=
  one (certified_pair (j:=18666) (d:=159) p5575608739 p5575609057 (by decide +kernel))
private theorem p7298699 : Nat.Prime 7298699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 2), (919, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p919 .nil)))) (by decide +kernel)
private theorem p5576206037 : Nat.Prime 5576206037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (191, 1), (7298699, 1)]) (.cons p2 (.cons p191 (.cons p7298699 .nil))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p64817 : Nat.Prime 64817 :=
  certified_prime (a:=3) (f:=[(2, 4), (4051, 1)]) (.cons p2 (.cons p4051 .nil)) (by decide +kernel)
private theorem p5576206511 : Nat.Prime 5576206511 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1229, 1), (64817, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1229 (.cons p64817 .nil))))) (by decide +kernel)
private theorem row18667 : Covered 18667 18668 :=
  one (certified_pair (j:=18667) (d:=237) p5576206037 p5576206511 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p39834307 : Nat.Prime 39834307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (653, 1), (3389, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p3389 .nil)))) (by decide +kernel)
private theorem p2788401491 : Nat.Prime 2788401491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (39834307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p39834307 .nil)))) (by decide +kernel)
private theorem p5576802983 : Nat.Prime 5576802983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2788401491, 1)]) (.cons p2 (.cons p2788401491 .nil)) (by decide +kernel)
private theorem p5576804381 : Nat.Prime 5576804381 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (739, 1), (2837, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p739 (.cons p2837 .nil)))))) (by decide +kernel)
private theorem row18668 : Covered 18668 18669 :=
  one (certified_pair (j:=18668) (d:=699) p5576802983 p5576804381 (by decide +kernel))
private theorem p16729 : Nat.Prime 16729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p301123 : Nat.Prime 301123 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (16729, 1)]) (.cons p2 (.cons p3 (.cons p16729 .nil))) (by decide +kernel)
private theorem p5577400207 : Nat.Prime 5577400207 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (7, 3), (301123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p301123 .nil)))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p11336183 : Nat.Prime 11336183 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (13, 2), (3049, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3049 .nil)))) (by decide +kernel)
private theorem p5577402037 : Nat.Prime 5577402037 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (41, 1), (11336183, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p11336183 .nil)))) (by decide +kernel)
private theorem row18669 : Covered 18669 18670 :=
  one (certified_pair (j:=18669) (d:=915) p5577400207 p5577402037 (by decide +kernel))
private theorem p3320237 : Nat.Prime 3320237 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (157, 1), (311, 1)]) (.cons p2 (.cons p17 (.cons p157 (.cons p311 .nil)))) (by decide +kernel)
private theorem p19921423 : Nat.Prime 19921423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3320237, 1)]) (.cons p2 (.cons p3 (.cons p3320237 .nil))) (by decide +kernel)
private theorem p5577998441 : Nat.Prime 5577998441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19921423, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19921423 .nil)))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p37619 : Nat.Prime 37619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2687, 1)]) (.cons p2 (.cons p7 (.cons p2687 .nil))) (by decide +kernel)
private theorem p1429523 : Nat.Prime 1429523 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (37619, 1)]) (.cons p2 (.cons p19 (.cons p37619 .nil))) (by decide +kernel)
private theorem p5577998747 : Nat.Prime 5577998747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1951, 1), (1429523, 1)]) (.cons p2 (.cons p1951 (.cons p1429523 .nil))) (by decide +kernel)
private theorem row18670 : Covered 18670 18671 :=
  one (certified_pair (j:=18670) (d:=153) p5577998441 p5577998747 (by decide +kernel))
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p91237 : Nat.Prime 91237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7603, 1)]) (.cons p2 (.cons p3 (.cons p7603 .nil))) (by decide +kernel)
private theorem p5578595129 : Nat.Prime 5578595129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7643, 1), (91237, 1)]) (.cons p2 (.cons p7643 (.cons p91237 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p5578597067 : Nat.Prime 5578597067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (317, 1), (953, 1), (1319, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p953 (.cons p1319 .nil))))) (by decide +kernel)
private theorem row18671 : Covered 18671 18672 :=
  one (certified_pair (j:=18671) (d:=969) p5578595129 p5578597067 (by decide +kernel))
private theorem p66418969 : Nat.Prime 66418969 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (127, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p127 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p5579193397 : Nat.Prime 5579193397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (66418969, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p66418969 .nil)))) (by decide +kernel)
private theorem p57559 : Nat.Prime 57559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (53, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p181 .nil)))) (by decide +kernel)
private theorem p5579193871 : Nat.Prime 5579193871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (359, 1), (57559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 (.cons p57559 .nil))))) (by decide +kernel)
private theorem row18672 : Covered 18672 18673 :=
  one (certified_pair (j:=18672) (d:=237) p5579193397 p5579193871 (by decide +kernel))
private theorem p14683661 : Nat.Prime 14683661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (137, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p137 (.cons p233 .nil))))) (by decide +kernel)
private theorem p5579791181 : Nat.Prime 5579791181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (14683661, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p14683661 .nil)))) (by decide +kernel)
private theorem p5579791223 : Nat.Prime 5579791223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (179, 1), (353, 1), (659, 1)]) (.cons p2 (.cons p67 (.cons p179 (.cons p353 (.cons p659 .nil))))) (by decide +kernel)
private theorem row18673 : Covered 18673 18674 :=
  one (certified_pair (j:=18673) (d:=21) p5579791181 p5579791223 (by decide +kernel))
private theorem p307121 : Nat.Prime 307121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p349 .nil)))) (by decide +kernel)
private theorem p5580388571 : Nat.Prime 5580388571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (79, 1), (307121, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p79 (.cons p307121 .nil))))) (by decide +kernel)
private theorem p5580389033 : Nat.Prime 5580389033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (173, 1), (257, 1), (541, 1)]) (.cons p2 (.cons p29 (.cons p173 (.cons p257 (.cons p541 .nil))))) (by decide +kernel)
private theorem row18674 : Covered 18674 18675 :=
  one (certified_pair (j:=18674) (d:=231) p5580388571 p5580389033 (by decide +kernel))
private theorem p186032879 : Nat.Prime 186032879 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (43, 1), (163, 1), (577, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p163 (.cons p577 .nil))))) (by decide +kernel)
private theorem p5580986371 : Nat.Prime 5580986371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (186032879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p186032879 .nil)))) (by decide +kernel)
private theorem p274223 : Nat.Prime 274223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (53, 1), (199, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p199 .nil)))) (by decide +kernel)
private theorem p5580986497 : Nat.Prime 5580986497 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 7), (3, 1), (53, 1), (274223, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p274223 .nil)))) (by decide +kernel)
private theorem row18675 : Covered 18675 18676 :=
  one (certified_pair (j:=18675) (d:=63) p5580986371 p5580986497 (by decide +kernel))
private theorem p2532479 : Nat.Prime 2532479 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (257, 1), (379, 1)]) (.cons p2 (.cons p13 (.cons p257 (.cons p379 .nil)))) (by decide +kernel)
private theorem p5581583717 : Nat.Prime 5581583717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (29, 1), (2532479, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p2532479 .nil)))) (by decide +kernel)
private theorem p99133 : Nat.Prime 99133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p751 .nil)))) (by decide +kernel)
private theorem p121338793 : Nat.Prime 121338793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (17, 1), (99133, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p99133 .nil)))) (by decide +kernel)
private theorem p5581584479 : Nat.Prime 5581584479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 1), (121338793, 1)]) (.cons p2 (.cons p23 (.cons p121338793 .nil))) (by decide +kernel)
private theorem row18676 : Covered 18676 18677 :=
  one (certified_pair (j:=18676) (d:=381) p5581583717 p5581584479 (by decide +kernel))
private theorem p146161 : Nat.Prime 146161 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p12862169 : Nat.Prime 12862169 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (146161, 1)]) (.cons p2 (.cons p11 (.cons p146161 .nil))) (by decide +kernel)
private theorem p5582181347 : Nat.Prime 5582181347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (12862169, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p12862169 .nil)))) (by decide +kernel)
private theorem p165349 : Nat.Prime 165349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p5582182241 : Nat.Prime 5582182241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (211, 1), (165349, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p165349 .nil)))) (by decide +kernel)
private theorem row18677 : Covered 18677 18678 :=
  one (certified_pair (j:=18677) (d:=447) p5582181347 p5582182241 (by decide +kernel))
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p45971 : Nat.Prime 45971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4597, 1)]) (.cons p2 (.cons p5 (.cons p4597 .nil))) (by decide +kernel)
private theorem p91943 : Nat.Prime 91943 :=
  certified_prime (a:=5) (f:=[(2, 1), (45971, 1)]) (.cons p2 (.cons p45971 .nil)) (by decide +kernel)
private theorem p5582778961 : Nat.Prime 5582778961 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (23, 1), (91943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p91943 .nil)))))) (by decide +kernel)
private theorem p972271 : Nat.Prime 972271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p277 .nil))))) (by decide +kernel)
private theorem p5582780083 : Nat.Prime 5582780083 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (29, 1), (972271, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p972271 .nil))))) (by decide +kernel)
private theorem row18678 : Covered 18678 18679 :=
  one (certified_pair (j:=18678) (d:=561) p5582778961 p5582780083 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p5583377081 : Nat.Prime 5583377081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (443, 1), (487, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p443 (.cons p487 (.cons p647 .nil))))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p41351 : Nat.Prime 41351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (827, 1)]) (.cons p2 (.cons p5 (.cons p827 .nil))) (by decide +kernel)
private theorem p96265129 : Nat.Prime 96265129 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (97, 1), (41351, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p41351 .nil)))) (by decide +kernel)
private theorem p5583377483 : Nat.Prime 5583377483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (96265129, 1)]) (.cons p2 (.cons p29 (.cons p96265129 .nil))) (by decide +kernel)
private theorem row18679 : Covered 18679 18680 :=
  one (certified_pair (j:=18679) (d:=201) p5583377081 p5583377483 (by decide +kernel))
private theorem p9830941 : Nat.Prime 9830941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (89, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p5583974489 : Nat.Prime 5583974489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (71, 1), (9830941, 1)]) (.cons p2 (.cons p71 (.cons p9830941 .nil))) (by decide +kernel)
private theorem p99713851 : Nat.Prime 99713851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (421, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p421 (.cons p1579 .nil))))) (by decide +kernel)
private theorem p2791987829 : Nat.Prime 2791987829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (99713851, 1)]) (.cons p2 (.cons p7 (.cons p99713851 .nil))) (by decide +kernel)
private theorem p5583975659 : Nat.Prime 5583975659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2791987829, 1)]) (.cons p2 (.cons p2791987829 .nil)) (by decide +kernel)
private theorem row18680 : Covered 18680 18681 :=
  one (certified_pair (j:=18680) (d:=585) p5583974489 p5583975659 (by decide +kernel))
private theorem p1730041 : Nat.Prime 1730041 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p5584572349 : Nat.Prime 5584572349 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (269, 1), (1730041, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p1730041 .nil)))) (by decide +kernel)
private theorem p930762241 : Nat.Prime 930762241 :=
  certified_prime (a:=13) (f:=[(2, 9), (3, 1), (5, 1), (17, 1), (7129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p7129 .nil))))) (by decide +kernel)
private theorem p5584573447 : Nat.Prime 5584573447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (930762241, 1)]) (.cons p2 (.cons p3 (.cons p930762241 .nil))) (by decide +kernel)
private theorem row18681 : Covered 18681 18682 :=
  one (certified_pair (j:=18681) (d:=549) p5584572349 p5584573447 (by decide +kernel))
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p22229 : Nat.Prime 22229 :=
  certified_prime (a:=2) (f:=[(2, 2), (5557, 1)]) (.cons p2 (.cons p5557 .nil)) (by decide +kernel)
private theorem p5068213 : Nat.Prime 5068213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (22229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p22229 .nil)))) (by decide +kernel)
private theorem p5585170727 : Nat.Prime 5585170727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (5068213, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p5068213 .nil)))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5585170781 : Nat.Prime 5585170781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3659, 1), (10903, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3659 (.cons p10903 .nil))))) (by decide +kernel)
private theorem row18682 : Covered 18682 18683 :=
  one (certified_pair (j:=18682) (d:=27) p5585170727 p5585170781 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p10783337 : Nat.Prime 10783337 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (61, 1), (1163, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p5585768567 : Nat.Prime 5585768567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (10783337, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p10783337 .nil)))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p70099 : Nat.Prime 70099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p5585768717 : Nat.Prime 5585768717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (1811, 1), (70099, 1)]) (.cons p2 (.cons p11 (.cons p1811 (.cons p70099 .nil)))) (by decide +kernel)
private theorem row18683 : Covered 18683 18684 :=
  one (certified_pair (j:=18683) (d:=75) p5585768567 p5585768717 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p25189 : Nat.Prime 25189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p2099 .nil))) (by decide +kernel)
private theorem p5586366043 : Nat.Prime 5586366043 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (37, 2), (25189, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p25189 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5586367081 : Nat.Prime 5586367081 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (19, 1), (571, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p571 (.cons p613 .nil))))))) (by decide +kernel)
private theorem row18684 : Covered 18684 18685 :=
  one (certified_pair (j:=18684) (d:=519) p5586366043 p5586367081 (by decide +kernel))
private theorem p5586964259 : Nat.Prime 5586964259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (61, 1), (829, 1), (1493, 1)]) (.cons p2 (.cons p37 (.cons p61 (.cons p829 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p21191 : Nat.Prime 21191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p5586964769 : Nat.Prime 5586964769 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (7, 1), (11, 1), (107, 1), (21191, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p107 (.cons p21191 .nil))))) (by decide +kernel)
private theorem row18685 : Covered 18685 18686 :=
  one (certified_pair (j:=18685) (d:=255) p5586964259 p5586964769 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p199555771 : Nat.Prime 199555771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1447, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1447 (.cons p4597 .nil))))) (by decide +kernel)
private theorem p5587561589 : Nat.Prime 5587561589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (199555771, 1)]) (.cons p2 (.cons p7 (.cons p199555771 .nil))) (by decide +kernel)
private theorem p51581 : Nat.Prime 51581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2579, 1)]) (.cons p2 (.cons p5 (.cons p2579 .nil))) (by decide +kernel)
private theorem p54163 : Nat.Prime 54163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5587563407 : Nat.Prime 5587563407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (51581, 1), (54163, 1)]) (.cons p2 (.cons p51581 (.cons p54163 .nil))) (by decide +kernel)
private theorem row18686 : Covered 18686 18687 :=
  one (certified_pair (j:=18686) (d:=909) p5587561589 p5587563407 (by decide +kernel))
private theorem p11117 : Nat.Prime 11117 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p5588160157 : Nat.Prime 5588160157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11117, 1), (13963, 1)]) (.cons p2 (.cons p3 (.cons p11117 (.cons p13963 .nil)))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p5588160871 : Nat.Prime 5588160871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 2), (347, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p347 (.cons p1487 .nil)))))) (by decide +kernel)
private theorem row18687 : Covered 18687 18688 :=
  one (certified_pair (j:=18687) (d:=357) p5588160157 p5588160871 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p354257 : Nat.Prime 354257 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (3163, 1)]) (.cons p2 (.cons p7 (.cons p3163 .nil))) (by decide +kernel)
private theorem p5588758433 : Nat.Prime 5588758433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (29, 1), (354257, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p354257 .nil)))) (by decide +kernel)
private theorem p19751 : Nat.Prime 19751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p355519 : Nat.Prime 355519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19751, 1)]) (.cons p2 (.cons p3 (.cons p19751 .nil))) (by decide +kernel)
private theorem p558875869 : Nat.Prime 558875869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (131, 1), (355519, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p355519 .nil)))) (by decide +kernel)
private theorem p5588758691 : Nat.Prime 5588758691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (558875869, 1)]) (.cons p2 (.cons p5 (.cons p558875869 .nil))) (by decide +kernel)
private theorem row18688 : Covered 18688 18689 :=
  one (certified_pair (j:=18688) (d:=129) p5588758433 p5588758691 (by decide +kernel))
private theorem p87443 : Nat.Prime 87443 :=
  certified_prime (a:=2) (f:=[(2, 1), (43721, 1)]) (.cons p2 (.cons p43721 .nil)) (by decide +kernel)
private theorem p5589356561 : Nat.Prime 5589356561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (47, 1), (87443, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p47 (.cons p87443 .nil))))) (by decide +kernel)
private theorem p1624813 : Nat.Prime 1624813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p2794678361 : Nat.Prime 2794678361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (1624813, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1624813 .nil)))) (by decide +kernel)
private theorem p5589356723 : Nat.Prime 5589356723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2794678361, 1)]) (.cons p2 (.cons p2794678361 .nil)) (by decide +kernel)
private theorem row18689 : Covered 18689 18690 :=
  one (certified_pair (j:=18689) (d:=81) p5589356561 p5589356723 (by decide +kernel))
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p5589954607 : Nat.Prime 5589954607 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (1801, 1), (5333, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1801 (.cons p5333 .nil))))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p310553 : Nat.Prime 310553 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3529, 1)]) (.cons p2 (.cons p11 (.cons p3529 .nil))) (by decide +kernel)
private theorem p6211061 : Nat.Prime 6211061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (310553, 1)]) (.cons p2 (.cons p5 (.cons p310553 .nil))) (by decide +kernel)
private theorem p5589954901 : Nat.Prime 5589954901 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (6211061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6211061 .nil)))) (by decide +kernel)
private theorem row18690 : Covered 18690 18691 :=
  one (certified_pair (j:=18690) (d:=147) p5589954607 p5589954901 (by decide +kernel))
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p50263 : Nat.Prime 50263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8377, 1)]) (.cons p2 (.cons p3 (.cons p8377 .nil))) (by decide +kernel)
private theorem p5590552439 : Nat.Prime 5590552439 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (19, 1), (2927, 1), (50263, 1)]) (.cons p2 (.cons p19 (.cons p2927 (.cons p50263 .nil)))) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p238627 : Nat.Prime 238627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p5590553357 : Nat.Prime 5590553357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5857, 1), (238627, 1)]) (.cons p2 (.cons p5857 (.cons p238627 .nil))) (by decide +kernel)
private theorem row18691 : Covered 18691 18692 :=
  one (certified_pair (j:=18691) (d:=459) p5590552439 p5590553357 (by decide +kernel))
private theorem p13977877 : Nat.Prime 13977877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (6229, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p6229 .nil))))) (by decide +kernel)
private theorem p5591150801 : Nat.Prime 5591150801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (13977877, 1)]) (.cons p2 (.cons p5 (.cons p13977877 .nil))) (by decide +kernel)
private theorem p1559161 : Nat.Prime 1559161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p71 .nil))))) (by decide +kernel)
private theorem p5591151347 : Nat.Prime 5591151347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (163, 1), (1559161, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p1559161 .nil)))) (by decide +kernel)
private theorem row18692 : Covered 18692 18693 :=
  one (certified_pair (j:=18692) (d:=273) p5591150801 p5591151347 (by decide +kernel))
private theorem p5591749243 : Nat.Prime 5591749243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (193, 1), (479, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p193 (.cons p479 (.cons p593 .nil)))))) (by decide +kernel)
private theorem p419801 : Nat.Prime 419801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (2099, 1)]) (.cons p2 (.cons p5 (.cons p2099 .nil))) (by decide +kernel)
private theorem p5591749321 : Nat.Prime 5591749321 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (37, 1), (419801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p419801 .nil))))) (by decide +kernel)
private theorem row18693 : Covered 18693 18694 :=
  one (certified_pair (j:=18693) (d:=39) p5591749243 p5591749321 (by decide +kernel))
private theorem p16561 : Nat.Prime 16561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p198733 : Nat.Prime 198733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (16561, 1)]) (.cons p2 (.cons p3 (.cons p16561 .nil))) (by decide +kernel)
private theorem p8346787 : Nat.Prime 8346787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (198733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p198733 .nil)))) (by decide +kernel)
private theorem p5592347291 : Nat.Prime 5592347291 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (67, 1), (8346787, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p8346787 .nil)))) (by decide +kernel)
private theorem p128761 : Nat.Prime 128761 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p5592347753 : Nat.Prime 5592347753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (61, 1), (89, 1), (128761, 1)]) (.cons p2 (.cons p61 (.cons p89 (.cons p128761 .nil)))) (by decide +kernel)
private theorem row18694 : Covered 18694 18695 :=
  one (certified_pair (j:=18694) (d:=231) p5592347291 p5592347753 (by decide +kernel))
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p814823 : Nat.Prime 814823 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (7687, 1)]) (.cons p2 (.cons p53 (.cons p7687 .nil))) (by decide +kernel)
private theorem p1398236269 : Nat.Prime 1398236269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (814823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p814823 .nil))))) (by decide +kernel)
private theorem p5592945077 : Nat.Prime 5592945077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1398236269, 1)]) (.cons p2 (.cons p1398236269 .nil)) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p559294651 : Nat.Prime 559294651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (709, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p709 (.cons p1753 .nil))))) (by decide +kernel)
private theorem p5592946511 : Nat.Prime 5592946511 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (559294651, 1)]) (.cons p2 (.cons p5 (.cons p559294651 .nil))) (by decide +kernel)
private theorem row18695 : Covered 18695 18696 :=
  one (certified_pair (j:=18695) (d:=717) p5592945077 p5592946511 (by decide +kernel))
private theorem p16647451 : Nat.Prime 16647451 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (43, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p43 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p5593543537 : Nat.Prime 5593543537 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (16647451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16647451 .nil)))) (by decide +kernel)
private theorem p23904037 : Nat.Prime 23904037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (3929, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3929 .nil)))) (by decide +kernel)
private theorem p5593544659 : Nat.Prime 5593544659 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (23904037, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23904037 .nil)))) (by decide +kernel)
private theorem row18696 : Covered 18696 18697 :=
  one (certified_pair (j:=18696) (d:=561) p5593543537 p5593544659 (by decide +kernel))
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p37379 : Nat.Prime 37379 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1699, 1)]) (.cons p2 (.cons p11 (.cons p1699 .nil))) (by decide +kernel)
private theorem p5594141141 : Nat.Prime 5594141141 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (1069, 1), (37379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1069 (.cons p37379 .nil))))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5594143727 : Nat.Prime 5594143727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (83, 1), (977, 1), (2029, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p977 (.cons p2029 .nil))))) (by decide +kernel)
private theorem row18697 : Covered 18697 18698 :=
  one (certified_pair (j:=18697) (d:=1293) p5594141141 p5594143727 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p2323397 : Nat.Prime 2323397 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (1609, 1)]) (.cons p2 (.cons p19 (.cons p1609 .nil))) (by decide +kernel)
private theorem p5594739977 : Nat.Prime 5594739977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (43, 1), (2323397, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p2323397 .nil)))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p353471 : Nat.Prime 353471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2719 .nil)))) (by decide +kernel)
private theorem p2120827 : Nat.Prime 2120827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (353471, 1)]) (.cons p2 (.cons p3 (.cons p353471 .nil))) (by decide +kernel)
private theorem p5594741627 : Nat.Prime 5594741627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1319, 1), (2120827, 1)]) (.cons p2 (.cons p1319 (.cons p2120827 .nil))) (by decide +kernel)
private theorem row18698 : Covered 18698 18699 :=
  one (certified_pair (j:=18698) (d:=825) p5594739977 p5594741627 (by decide +kernel))
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p51071 : Nat.Prime 51071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (5107, 1)]) (.cons p2 (.cons p5 (.cons p5107 .nil))) (by decide +kernel)
private theorem p16955573 : Nat.Prime 16955573 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (51071, 1)]) (.cons p2 (.cons p83 (.cons p51071 .nil))) (by decide +kernel)
private theorem p5595339091 : Nat.Prime 5595339091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (16955573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p16955573 .nil))))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p5595339313 : Nat.Prime 5595339313 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (4027, 1), (9649, 1)]) (.cons p2 (.cons p3 (.cons p4027 (.cons p9649 .nil)))) (by decide +kernel)
private theorem row18699 : Covered 18699 18700 :=
  one (certified_pair (j:=18699) (d:=111) p5595339091 p5595339313 (by decide +kernel))
private theorem p5595937031 : Nat.Prime 5595937031 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (47, 1), (617, 1), (839, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p617 (.cons p839 .nil)))))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p199854937 : Nat.Prime 199854937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1451, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p1451 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p5595938237 : Nat.Prime 5595938237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (199854937, 1)]) (.cons p2 (.cons p7 (.cons p199854937 .nil))) (by decide +kernel)
private theorem row18700 : Covered 18700 18701 :=
  one (certified_pair (j:=18700) (d:=603) p5595937031 p5595938237 (by decide +kernel))
private theorem p26398753 : Nat.Prime 26398753 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (41, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p353 .nil))))) (by decide +kernel)
private theorem p2798267819 : Nat.Prime 2798267819 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (26398753, 1)]) (.cons p2 (.cons p53 (.cons p26398753 .nil))) (by decide +kernel)
private theorem p5596535639 : Nat.Prime 5596535639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2798267819, 1)]) (.cons p2 (.cons p2798267819 .nil)) (by decide +kernel)
private theorem p5596536557 : Nat.Prime 5596536557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (151, 1), (421, 1), (1693, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p421 (.cons p1693 .nil))))) (by decide +kernel)
private theorem row18701 : Covered 18701 18702 :=
  one (certified_pair (j:=18701) (d:=459) p5596535639 p5596536557 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p752303 : Nat.Prime 752303 :=
  certified_prime (a:=5) (f:=[(2, 1), (509, 1), (739, 1)]) (.cons p2 (.cons p509 (.cons p739 .nil))) (by decide +kernel)
private theorem p5597134321 : Nat.Prime 5597134321 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (31, 1), (752303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p752303 .nil))))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p1290257 : Nat.Prime 1290257 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (7331, 1)]) (.cons p2 (.cons p11 (.cons p7331 .nil))) (by decide +kernel)
private theorem p5597134867 : Nat.Prime 5597134867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (241, 1), (1290257, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p1290257 .nil)))) (by decide +kernel)
private theorem row18702 : Covered 18702 18703 :=
  one (certified_pair (j:=18702) (d:=273) p5597134321 p5597134867 (by decide +kernel))
private theorem p5597732981 : Nat.Prime 5597732981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (113, 1), (331, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 (.cons p331 (.cons p1069 .nil)))))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p45599 : Nat.Prime 45599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3257, 1)]) (.cons p2 (.cons p7 (.cons p3257 .nil))) (by decide +kernel)
private theorem p254442421 : Nat.Prime 254442421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (45599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p45599 .nil))))) (by decide +kernel)
private theorem p5597733263 : Nat.Prime 5597733263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (254442421, 1)]) (.cons p2 (.cons p11 (.cons p254442421 .nil))) (by decide +kernel)
private theorem row18703 : Covered 18703 18704 :=
  one (certified_pair (j:=18703) (d:=141) p5597732981 p5597733263 (by decide +kernel))
private theorem p559833163 : Nat.Prime 559833163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (337, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p337 (.cons p1069 .nil)))))) (by decide +kernel)
private theorem p5598331631 : Nat.Prime 5598331631 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (559833163, 1)]) (.cons p2 (.cons p5 (.cons p559833163 .nil))) (by decide +kernel)
private theorem p28562917 : Nat.Prime 28562917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (839, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p2837 .nil)))) (by decide +kernel)
private theorem p5598331733 : Nat.Prime 5598331733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (28562917, 1)]) (.cons p2 (.cons p7 (.cons p28562917 .nil))) (by decide +kernel)
private theorem row18704 : Covered 18704 18705 :=
  one (certified_pair (j:=18704) (d:=51) p5598331631 p5598331733 (by decide +kernel))
private theorem p952199 : Nat.Prime 952199 :=
  certified_prime (a:=17) (f:=[(2, 1), (13, 1), (53, 1), (691, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p691 .nil)))) (by decide +kernel)
private theorem p5598930121 : Nat.Prime 5598930121 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (952199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p952199 .nil))))) (by decide +kernel)
private theorem p17449 : Nat.Prime 17449 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p53479 : Nat.Prime 53479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p5598930427 : Nat.Prime 5598930427 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 1), (17449, 1), (53479, 1)]) (.cons p2 (.cons p3 (.cons p17449 (.cons p53479 .nil)))) (by decide +kernel)
private theorem row18705 : Covered 18705 18706 :=
  one (certified_pair (j:=18705) (d:=153) p5598930121 p5598930427 (by decide +kernel))
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p333623 : Nat.Prime 333623 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (5381, 1)]) (.cons p2 (.cons p31 (.cons p5381 .nil))) (by decide +kernel)
private theorem p5599528433 : Nat.Prime 5599528433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1049, 1), (333623, 1)]) (.cons p2 (.cons p1049 (.cons p333623 .nil))) (by decide +kernel)
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p31397 : Nat.Prime 31397 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (167, 1)]) (.cons p2 (.cons p47 (.cons p167 .nil))) (by decide +kernel)
private theorem p5599529363 : Nat.Prime 5599529363 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (12739, 1), (31397, 1)]) (.cons p2 (.cons p7 (.cons p12739 (.cons p31397 .nil)))) (by decide +kernel)
private theorem row18706 : Covered 18706 18707 :=
  one (certified_pair (j:=18706) (d:=465) p5599528433 p5599529363 (by decide +kernel))
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p30307 : Nat.Prime 30307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p5051 .nil))) (by decide +kernel)
private theorem p5600127461 : Nat.Prime 5600127461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (9239, 1), (30307, 1)]) (.cons p2 (.cons p5 (.cons p9239 (.cons p30307 .nil)))) (by decide +kernel)
private theorem p5600127647 : Nat.Prime 5600127647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (131, 1), (4441, 1), (4813, 1)]) (.cons p2 (.cons p131 (.cons p4441 (.cons p4813 .nil)))) (by decide +kernel)
private theorem row18707 : Covered 18707 18708 :=
  one (certified_pair (j:=18707) (d:=93) p5600127461 p5600127647 (by decide +kernel))
private theorem p86351 : Nat.Prime 86351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (11, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5600725861 : Nat.Prime 5600725861 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (47, 1), (86351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p47 (.cons p86351 .nil)))))) (by decide +kernel)
private theorem p312401 : Nat.Prime 312401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p3748813 : Nat.Prime 3748813 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (312401, 1)]) (.cons p2 (.cons p3 (.cons p312401 .nil))) (by decide +kernel)
private theorem p5600726623 : Nat.Prime 5600726623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (83, 1), (3748813, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3748813 .nil)))) (by decide +kernel)
private theorem row18708 : Covered 18708 18709 :=
  one (certified_pair (j:=18708) (d:=381) p5600725861 p5600726623 (by decide +kernel))
private theorem p707953 : Nat.Prime 707953 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 3), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5601324137 : Nat.Prime 5601324137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (43, 1), (707953, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p707953 .nil)))) (by decide +kernel)
private theorem p16333 : Nat.Prime 16333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p261329 : Nat.Prime 261329 :=
  certified_prime (a:=3) (f:=[(2, 4), (16333, 1)]) (.cons p2 (.cons p16333 .nil)) (by decide +kernel)
private theorem p5601325787 : Nat.Prime 5601325787 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (1531, 1), (261329, 1)]) (.cons p2 (.cons p7 (.cons p1531 (.cons p261329 .nil)))) (by decide +kernel)
private theorem row18709 : Covered 18709 18710 :=
  one (certified_pair (j:=18709) (d:=825) p5601324137 p5601325787 (by decide +kernel))
private theorem p67751 : Nat.Prime 67751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p2800961843 : Nat.Prime 2800961843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2953, 1), (67751, 1)]) (.cons p2 (.cons p7 (.cons p2953 (.cons p67751 .nil)))) (by decide +kernel)
private theorem p5601923687 : Nat.Prime 5601923687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2800961843, 1)]) (.cons p2 (.cons p2800961843 .nil)) (by decide +kernel)
private theorem p678199 : Nat.Prime 678199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (61, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p109 .nil))))) (by decide +kernel)
private theorem p5601923741 : Nat.Prime 5601923741 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (59, 1), (678199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p678199 .nil))))) (by decide +kernel)
private theorem row18710 : Covered 18710 18711 :=
  one (certified_pair (j:=18710) (d:=27) p5601923687 p5601923741 (by decide +kernel))
private theorem p1318861 : Nat.Prime 1318861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p431 .nil))))) (by decide +kernel)
private theorem p7913167 : Nat.Prime 7913167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1318861, 1)]) (.cons p2 (.cons p3 (.cons p1318861 .nil))) (by decide +kernel)
private theorem p933753707 : Nat.Prime 933753707 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (7913167, 1)]) (.cons p2 (.cons p59 (.cons p7913167 .nil))) (by decide +kernel)
private theorem p5602522243 : Nat.Prime 5602522243 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (933753707, 1)]) (.cons p2 (.cons p3 (.cons p933753707 .nil))) (by decide +kernel)
private theorem p4863301 : Nat.Prime 4863301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p5602522753 : Nat.Prime 5602522753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 2), (4863301, 1)]) (.cons p2 (.cons p3 (.cons p4863301 .nil))) (by decide +kernel)
private theorem row18711 : Covered 18711 18712 :=
  one (certified_pair (j:=18711) (d:=255) p5602522243 p5602522753 (by decide +kernel))
private theorem p3568867 : Nat.Prime 3568867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (61, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p199 .nil))))) (by decide +kernel)
private theorem p5603121191 : Nat.Prime 5603121191 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (157, 1), (3568867, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p3568867 .nil)))) (by decide +kernel)
private theorem p4391161 : Nat.Prime 4391161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p37 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p5603121437 : Nat.Prime 5603121437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (4391161, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p4391161 .nil)))) (by decide +kernel)
private theorem row18712 : Covered 18712 18713 :=
  one (certified_pair (j:=18712) (d:=123) p5603121191 p5603121437 (by decide +kernel))
private theorem p5603719811 : Nat.Prime 5603719811 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (1409, 1), (30593, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1409 (.cons p30593 .nil))))) (by decide +kernel)
private theorem p5603720513 : Nat.Prime 5603720513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (13, 1), (47, 2), (3049, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p3049 .nil)))) (by decide +kernel)
private theorem row18713 : Covered 18713 18714 :=
  one (certified_pair (j:=18713) (d:=351) p5603719811 p5603720513 (by decide +kernel))
private theorem p23189 : Nat.Prime 23189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4916069 : Nat.Prime 4916069 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (23189, 1)]) (.cons p2 (.cons p53 (.cons p23189 .nil))) (by decide +kernel)
private theorem p5604318661 : Nat.Prime 5604318661 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (4916069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p4916069 .nil))))) (by decide +kernel)
private theorem p7983361 : Nat.Prime 7983361 :=
  certified_prime (a:=23) (f:=[(2, 8), (3, 4), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p5604319423 : Nat.Prime 5604319423 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (7983361, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7983361 .nil)))) (by decide +kernel)
private theorem row18714 : Covered 18714 18715 :=
  one (certified_pair (j:=18714) (d:=381) p5604318661 p5604319423 (by decide +kernel))
private theorem p5604917921 : Nat.Prime 5604917921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 2), (19, 1), (191, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p191 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p5604917987 : Nat.Prime 5604917987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (31, 1), (233, 1), (787, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p31 (.cons p233 (.cons p787 .nil)))))) (by decide +kernel)
private theorem row18715 : Covered 18715 18716 :=
  one (certified_pair (j:=18715) (d:=33) p5604917921 p5604917987 (by decide +kernel))
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p50049257 : Nat.Prime 50049257 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1), (9241, 1)]) (.cons p2 (.cons p677 (.cons p9241 .nil))) (by decide +kernel)
private theorem p700689599 : Nat.Prime 700689599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (50049257, 1)]) (.cons p2 (.cons p7 (.cons p50049257 .nil))) (by decide +kernel)
private theorem p5605516793 : Nat.Prime 5605516793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (700689599, 1)]) (.cons p2 (.cons p700689599 .nil)) (by decide +kernel)
private theorem p17909 : Nat.Prime 17909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p2802758501 : Nat.Prime 2802758501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (313, 1), (17909, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p17909 .nil)))) (by decide +kernel)
private theorem p5605517003 : Nat.Prime 5605517003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2802758501, 1)]) (.cons p2 (.cons p2802758501 .nil)) (by decide +kernel)
private theorem row18716 : Covered 18716 18717 :=
  one (certified_pair (j:=18716) (d:=105) p5605516793 p5605517003 (by decide +kernel))
private theorem p7541 : Nat.Prime 7541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5606115139 : Nat.Prime 5606115139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (13, 1), (353, 1), (7541, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p353 (.cons p7541 .nil))))) (by decide +kernel)
private theorem p7299631 : Nat.Prime 7299631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p5606116609 : Nat.Prime 5606116609 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 8), (3, 1), (7299631, 1)]) (.cons p2 (.cons p3 (.cons p7299631 .nil))) (by decide +kernel)
private theorem row18717 : Covered 18717 18718 :=
  one (certified_pair (j:=18717) (d:=735) p5606115139 p5606116609 (by decide +kernel))
private theorem p22901 : Nat.Prime 22901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p27756013 : Nat.Prime 27756013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (101, 1), (22901, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p22901 .nil)))) (by decide +kernel)
private theorem p5606714627 : Nat.Prime 5606714627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (27756013, 1)]) (.cons p2 (.cons p101 (.cons p27756013 .nil))) (by decide +kernel)
private theorem p14533 : Nat.Prime 14533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p5606715137 : Nat.Prime 5606715137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (11, 1), (137, 1), (14533, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p14533 .nil)))) (by decide +kernel)
private theorem row18718 : Covered 18718 18719 :=
  one (certified_pair (j:=18718) (d:=255) p5606714627 p5606715137 (by decide +kernel))
private theorem p7115879 : Nat.Prime 7115879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 3), (11, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p5607312653 : Nat.Prime 5607312653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (197, 1), (7115879, 1)]) (.cons p2 (.cons p197 (.cons p7115879 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p28657 : Nat.Prime 28657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p5607315191 : Nat.Prime 5607315191 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (1151, 1), (28657, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1151 (.cons p28657 .nil))))) (by decide +kernel)
private theorem row18719 : Covered 18719 18720 :=
  one (certified_pair (j:=18719) (d:=1269) p5607312653 p5607315191 (by decide +kernel))
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p89261 : Nat.Prime 89261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4463, 1)]) (.cons p2 (.cons p5 (.cons p4463 .nil))) (by decide +kernel)
private theorem p5607911587 : Nat.Prime 5607911587 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (37, 1), (283, 1), (89261, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p283 (.cons p89261 .nil))))) (by decide +kernel)
private theorem p5607914401 : Nat.Prime 5607914401 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 2), (5, 2), (11, 2), (41, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 (.cons p157 .nil)))))) (by decide +kernel)
private theorem row18720 : Covered 18720 18721 :=
  one (certified_pair (j:=18720) (d:=1407) p5607911587 p5607914401 (by decide +kernel))
private theorem p27143 : Nat.Prime 27143 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (331, 1)]) (.cons p2 (.cons p41 (.cons p331 .nil))) (by decide +kernel)
private theorem p54287 : Nat.Prime 54287 :=
  certified_prime (a:=5) (f:=[(2, 1), (27143, 1)]) (.cons p2 (.cons p27143 .nil)) (by decide +kernel)
private theorem p434297 : Nat.Prime 434297 :=
  certified_prime (a:=3) (f:=[(2, 3), (54287, 1)]) (.cons p2 (.cons p54287 .nil)) (by decide +kernel)
private theorem p5608511459 : Nat.Prime 5608511459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (587, 1), (434297, 1)]) (.cons p2 (.cons p11 (.cons p587 (.cons p434297 .nil)))) (by decide +kernel)
private theorem p119881 : Nat.Prime 119881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p175266023 : Nat.Prime 175266023 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (43, 1), (119881, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p119881 .nil)))) (by decide +kernel)
private theorem p5608512737 : Nat.Prime 5608512737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (175266023, 1)]) (.cons p2 (.cons p175266023 .nil)) (by decide +kernel)
private theorem row18721 : Covered 18721 18722 :=
  one (certified_pair (j:=18721) (d:=639) p5608511459 p5608512737 (by decide +kernel))
private theorem p5609111099 : Nat.Prime 5609111099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1499, 1), (1870951, 1)]) (.cons p2 (.cons p1499 (.cons p1870951 .nil))) (by decide +kernel)
private theorem p5609111369 : Nat.Prime 5609111369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (157, 1), (397, 1), (1607, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p397 (.cons p1607 .nil))))) (by decide +kernel)
private theorem row18722 : Covered 18722 18723 :=
  one (certified_pair (j:=18722) (d:=135) p5609111099 p5609111369 (by decide +kernel))
private theorem p715889 : Nat.Prime 715889 :=
  certified_prime (a:=3) (f:=[(2, 4), (101, 1), (443, 1)]) (.cons p2 (.cons p101 (.cons p443 .nil))) (by decide +kernel)
private theorem p1431779 : Nat.Prime 1431779 :=
  certified_prime (a:=2) (f:=[(2, 1), (715889, 1)]) (.cons p2 (.cons p715889 .nil)) (by decide +kernel)
private theorem p5609710123 : Nat.Prime 5609710123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (653, 1), (1431779, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p1431779 .nil)))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p59627 : Nat.Prime 59627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4259, 1)]) (.cons p2 (.cons p7 (.cons p4259 .nil))) (by decide +kernel)
private theorem p3339113 : Nat.Prime 3339113 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (59627, 1)]) (.cons p2 (.cons p7 (.cons p59627 .nil))) (by decide +kernel)
private theorem p6678227 : Nat.Prime 6678227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3339113, 1)]) (.cons p2 (.cons p3339113 .nil)) (by decide +kernel)
private theorem p5609710681 : Nat.Prime 5609710681 :=
  certified_prime_with_fuel (fuel:=33) (a:=41) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (6678227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6678227 .nil))))) (by decide +kernel)
private theorem row18723 : Covered 18723 18724 :=
  one (certified_pair (j:=18723) (d:=279) p5609710123 p5609710681 (by decide +kernel))
private theorem p21521 : Nat.Prime 21521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p5610309491 : Nat.Prime 5610309491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (131, 1), (199, 1), (21521, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p199 (.cons p21521 .nil))))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p132169 : Nat.Prime 132169 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p5507 .nil))) (by decide +kernel)
private theorem p5610309713 : Nat.Prime 5610309713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (379, 1), (132169, 1)]) (.cons p2 (.cons p7 (.cons p379 (.cons p132169 .nil)))) (by decide +kernel)
private theorem row18724 : Covered 18724 18725 :=
  one (certified_pair (j:=18724) (d:=111) p5610309491 p5610309713 (by decide +kernel))
private theorem p17011 : Nat.Prime 17011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p147655481 : Nat.Prime 147655481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (31, 1), (17011, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p17011 .nil))))) (by decide +kernel)
private theorem p5610908279 : Nat.Prime 5610908279 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (19, 1), (147655481, 1)]) (.cons p2 (.cons p19 (.cons p147655481 .nil))) (by decide +kernel)
private theorem p61057 : Nat.Prime 61057 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p366343 : Nat.Prime 366343 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61057, 1)]) (.cons p2 (.cons p3 (.cons p61057 .nil))) (by decide +kernel)
private theorem p5610909389 : Nat.Prime 5610909389 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (7, 1), (547, 1), (366343, 1)]) (.cons p2 (.cons p7 (.cons p547 (.cons p366343 .nil)))) (by decide +kernel)
private theorem row18725 : Covered 18725 18726 :=
  one (certified_pair (j:=18725) (d:=555) p5610908279 p5610909389 (by decide +kernel))
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p916913 : Nat.Prime 916913 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (3371, 1)]) (.cons p2 (.cons p17 (.cons p3371 .nil))) (by decide +kernel)
private theorem p155875211 : Nat.Prime 155875211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (916913, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p916913 .nil)))) (by decide +kernel)
private theorem p5611507597 : Nat.Prime 5611507597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (155875211, 1)]) (.cons p2 (.cons p3 (.cons p155875211 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p5611508599 : Nat.Prime 5611508599 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (103, 1), (619, 1), (14669, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p619 (.cons p14669 .nil))))) (by decide +kernel)
private theorem row18726 : Covered 18726 18727 :=
  one (certified_pair (j:=18726) (d:=501) p5611507597 p5611508599 (by decide +kernel))
private theorem p15439 : Nat.Prime 15439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p181751 : Nat.Prime 181751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (727, 1)]) (.cons p2 (.cons p5 (.cons p727 .nil))) (by decide +kernel)
private theorem p5612107379 : Nat.Prime 5612107379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (15439, 1), (181751, 1)]) (.cons p2 (.cons p15439 (.cons p181751 .nil))) (by decide +kernel)
private theorem p58921 : Nat.Prime 58921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p5612107409 : Nat.Prime 5612107409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5953, 1), (58921, 1)]) (.cons p2 (.cons p5953 (.cons p58921 .nil))) (by decide +kernel)
private theorem row18727 : Covered 18727 18728 :=
  one (certified_pair (j:=18727) (d:=15) p5612107379 p5612107409 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p5612706611 : Nat.Prime 5612706611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (113, 1), (313, 1), (2267, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 (.cons p313 (.cons p2267 .nil)))))) (by decide +kernel)
private theorem p350794177 : Nat.Prime 350794177 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (59, 1), (173, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p173 (.cons p179 .nil))))) (by decide +kernel)
private theorem p5612706833 : Nat.Prime 5612706833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (350794177, 1)]) (.cons p2 (.cons p350794177 .nil)) (by decide +kernel)
private theorem row18728 : Covered 18728 18729 :=
  one (certified_pair (j:=18728) (d:=111) p5612706611 p5612706833 (by decide +kernel))
private theorem p9461 : Nat.Prime 9461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p19777 : Nat.Prime 19777 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p5613305911 : Nat.Prime 5613305911 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (9461, 1), (19777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9461 (.cons p19777 .nil))))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p104953 : Nat.Prime 104953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p4373 .nil))) (by decide +kernel)
private theorem p5613306253 : Nat.Prime 5613306253 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (4457, 1), (104953, 1)]) (.cons p2 (.cons p3 (.cons p4457 (.cons p104953 .nil)))) (by decide +kernel)
private theorem row18729 : Covered 18729 18730 :=
  one (certified_pair (j:=18729) (d:=171) p5613305911 p5613306253 (by decide +kernel))
private theorem p5613905111 : Nat.Prime 5613905111 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 3), (19, 1), (79, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p79 (.cons p281 .nil)))))) (by decide +kernel)
private theorem p12553 : Nat.Prime 12553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p1656997 : Nat.Prime 1656997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (12553, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12553 .nil)))) (by decide +kernel)
private theorem p5613905837 : Nat.Prime 5613905837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (1656997, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1656997 .nil)))) (by decide +kernel)
private theorem row18730 : Covered 18730 18731 :=
  one (certified_pair (j:=18730) (d:=363) p5613905111 p5613905837 (by decide +kernel))
private theorem p12996539 : Nat.Prime 12996539 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (307, 1), (347, 1)]) (.cons p2 (.cons p61 (.cons p307 (.cons p347 .nil)))) (by decide +kernel)
private theorem p233937703 : Nat.Prime 233937703 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 2), (12996539, 1)]) (.cons p2 (.cons p3 (.cons p12996539 .nil))) (by decide +kernel)
private theorem p1403626219 : Nat.Prime 1403626219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (233937703, 1)]) (.cons p2 (.cons p3 (.cons p233937703 .nil))) (by decide +kernel)
private theorem p5614504877 : Nat.Prime 5614504877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1403626219, 1)]) (.cons p2 (.cons p1403626219 .nil)) (by decide +kernel)
private theorem p5614504919 : Nat.Prime 5614504919 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (97, 1), (443, 1), (5939, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p443 (.cons p5939 .nil))))) (by decide +kernel)
private theorem row18731 : Covered 18731 18732 :=
  one (certified_pair (j:=18731) (d:=21) p5614504877 p5614504919 (by decide +kernel))
private theorem p3544889 : Nat.Prime 3544889 :=
  certified_prime (a:=6) (f:=[(2, 3), (71, 1), (79, 2)]) (.cons p2 (.cons p71 (.cons p79 .nil))) (by decide +kernel)
private theorem p5615104177 : Nat.Prime 5615104177 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 2), (11, 1), (3544889, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3544889 .nil)))) (by decide +kernel)
private theorem p5615104531 : Nat.Prime 5615104531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (1409, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1409 (.cons p2711 .nil)))))) (by decide +kernel)
private theorem row18732 : Covered 18732 18733 :=
  one (certified_pair (j:=18732) (d:=177) p5615104177 p5615104531 (by decide +kernel))
private theorem p27947 : Nat.Prime 27947 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (157, 1)]) (.cons p2 (.cons p89 (.cons p157 .nil))) (by decide +kernel)
private theorem p167683 : Nat.Prime 167683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (27947, 1)]) (.cons p2 (.cons p3 (.cons p27947 .nil))) (by decide +kernel)
private theorem p5615703671 : Nat.Prime 5615703671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (197, 1), (167683, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p197 (.cons p167683 .nil))))) (by decide +kernel)
private theorem p58189 : Nat.Prime 58189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p373 .nil)))) (by decide +kernel)
private theorem p5615704013 : Nat.Prime 5615704013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (1049, 1), (58189, 1)]) (.cons p2 (.cons p23 (.cons p1049 (.cons p58189 .nil)))) (by decide +kernel)
private theorem row18733 : Covered 18733 18734 :=
  one (certified_pair (j:=18733) (d:=171) p5615703671 p5615704013 (by decide +kernel))
private theorem p695087 : Nat.Prime 695087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (131, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p379 .nil)))) (by decide +kernel)
private theorem p2808151481 : Nat.Prime 2808151481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (101, 1), (695087, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p695087 .nil)))) (by decide +kernel)
private theorem p5616302963 : Nat.Prime 5616302963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2808151481, 1)]) (.cons p2 (.cons p2808151481 .nil)) (by decide +kernel)
private theorem p8317 : Nat.Prime 8317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5616303761 : Nat.Prime 5616303761 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (23, 1), (367, 1), (8317, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p367 (.cons p8317 .nil))))) (by decide +kernel)
private theorem row18734 : Covered 18734 18735 :=
  one (certified_pair (j:=18734) (d:=399) p5616302963 p5616303761 (by decide +kernel))
private theorem p6592609 : Nat.Prime 6592609 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 2), (11, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2081 .nil)))) (by decide +kernel)
private theorem p5616902869 : Nat.Prime 5616902869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (6592609, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p6592609 .nil)))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p11131 : Nat.Prime 11131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p5616902959 : Nat.Prime 5616902959 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (2713, 1), (11131, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2713 (.cons p11131 .nil))))) (by decide +kernel)
private theorem row18735 : Covered 18735 18736 :=
  one (certified_pair (j:=18735) (d:=45) p5616902869 p5616902959 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5617501889 : Nat.Prime 5617501889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (239, 1), (257, 1), (1429, 1)]) (.cons p2 (.cons p239 (.cons p257 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p30841 : Nat.Prime 30841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 .nil)))) (by decide +kernel)
private theorem p2808751553 : Nat.Prime 2808751553 :=
  certified_prime (a:=3) (f:=[(2, 6), (1423, 1), (30841, 1)]) (.cons p2 (.cons p1423 (.cons p30841 .nil))) (by decide +kernel)
private theorem p5617503107 : Nat.Prime 5617503107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2808751553, 1)]) (.cons p2 (.cons p2808751553 .nil)) (by decide +kernel)
private theorem row18736 : Covered 18736 18737 :=
  one (certified_pair (j:=18736) (d:=609) p5617501889 p5617503107 (by decide +kernel))
private theorem p76771 : Nat.Prime 76771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p853 .nil)))) (by decide +kernel)
private theorem p5618101781 : Nat.Prime 5618101781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (3659, 1), (76771, 1)]) (.cons p2 (.cons p5 (.cons p3659 (.cons p76771 .nil)))) (by decide +kernel)
private theorem p21280691 : Nat.Prime 21280691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (773, 1), (2753, 1)]) (.cons p2 (.cons p5 (.cons p773 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p255368293 : Nat.Prime 255368293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (21280691, 1)]) (.cons p2 (.cons p3 (.cons p21280691 .nil))) (by decide +kernel)
private theorem p5618102447 : Nat.Prime 5618102447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (255368293, 1)]) (.cons p2 (.cons p11 (.cons p255368293 .nil))) (by decide +kernel)
private theorem row18737 : Covered 18737 18738 :=
  one (certified_pair (j:=18737) (d:=333) p5618101781 p5618102447 (by decide +kernel))
private theorem p936450241 : Nat.Prime 936450241 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (5, 1), (11, 1), (71, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 (.cons p1249 .nil)))))) (by decide +kernel)
private theorem p5618701447 : Nat.Prime 5618701447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (936450241, 1)]) (.cons p2 (.cons p3 (.cons p936450241 .nil))) (by decide +kernel)
private theorem p5618702077 : Nat.Prime 5618702077 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (89, 1), (499, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89 (.cons p499 (.cons p811 .nil)))))) (by decide +kernel)
private theorem row18738 : Covered 18738 18739 :=
  one (certified_pair (j:=18738) (d:=315) p5618701447 p5618702077 (by decide +kernel))
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p1169713 : Nat.Prime 1169713 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (8123, 1)]) (.cons p2 (.cons p3 (.cons p8123 .nil))) (by decide +kernel)
private theorem p5619301253 : Nat.Prime 5619301253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1201, 1), (1169713, 1)]) (.cons p2 (.cons p1201 (.cons p1169713 .nil))) (by decide +kernel)
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p81239 : Nat.Prime 81239 :=
  certified_prime (a:=7) (f:=[(2, 1), (151, 1), (269, 1)]) (.cons p2 (.cons p151 (.cons p269 .nil))) (by decide +kernel)
private theorem p5619301631 : Nat.Prime 5619301631 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (6917, 1), (81239, 1)]) (.cons p2 (.cons p5 (.cons p6917 (.cons p81239 .nil)))) (by decide +kernel)
private theorem row18739 : Covered 18739 18740 :=
  one (certified_pair (j:=18739) (d:=189) p5619301253 p5619301631 (by decide +kernel))
private theorem p136207 : Nat.Prime 136207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p47 .nil))))) (by decide +kernel)
private theorem p5619900821 : Nat.Prime 5619900821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (2063, 1), (136207, 1)]) (.cons p2 (.cons p5 (.cons p2063 (.cons p136207 .nil)))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p26591 : Nat.Prime 26591 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (2659, 1)]) (.cons p2 (.cons p5 (.cons p2659 .nil))) (by decide +kernel)
private theorem p105673 : Nat.Prime 105673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p5619901487 : Nat.Prime 5619901487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (26591, 1), (105673, 1)]) (.cons p2 (.cons p26591 (.cons p105673 .nil))) (by decide +kernel)
private theorem row18740 : Covered 18740 18741 :=
  one (certified_pair (j:=18740) (d:=333) p5619900821 p5619901487 (by decide +kernel))
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p5620500187 : Nat.Prime 5620500187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (661, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p661 (.cons p11909 .nil)))))) (by decide +kernel)
private theorem p405871 : Nat.Prime 405871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (83, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p163 .nil))))) (by decide +kernel)
private theorem p5620501609 : Nat.Prime 5620501609 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (577, 1), (405871, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p405871 .nil)))) (by decide +kernel)
private theorem row18741 : Covered 18741 18742 :=
  one (certified_pair (j:=18741) (d:=711) p5620500187 p5620501609 (by decide +kernel))
private theorem p5621100101 : Nat.Prime 5621100101 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (487, 1), (1499, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p487 (.cons p1499 .nil)))))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p51061 : Nat.Prime 51061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p5621101247 : Nat.Prime 5621101247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (2897, 1), (51061, 1)]) (.cons p2 (.cons p19 (.cons p2897 (.cons p51061 .nil)))) (by decide +kernel)
private theorem row18742 : Covered 18742 18743 :=
  one (certified_pair (j:=18742) (d:=573) p5621100101 p5621101247 (by decide +kernel))
private theorem p70201 : Nat.Prime 70201 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1544423 : Nat.Prime 1544423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (70201, 1)]) (.cons p2 (.cons p11 (.cons p70201 .nil))) (by decide +kernel)
private theorem p30888461 : Nat.Prime 30888461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (1544423, 1)]) (.cons p2 (.cons p5 (.cons p1544423 .nil))) (by decide +kernel)
private theorem p5621699903 : Nat.Prime 5621699903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (30888461, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p30888461 .nil)))) (by decide +kernel)
private theorem p167213 : Nat.Prime 167213 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2459, 1)]) (.cons p2 (.cons p17 (.cons p2459 .nil))) (by decide +kernel)
private theorem p5621701061 : Nat.Prime 5621701061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (41, 2), (167213, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p167213 .nil)))) (by decide +kernel)
private theorem row18743 : Covered 18743 18744 :=
  one (certified_pair (j:=18743) (d:=579) p5621699903 p5621701061 (by decide +kernel))
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p296441 : Nat.Prime 296441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7411, 1)]) (.cons p2 (.cons p5 (.cons p7411 .nil))) (by decide +kernel)
private theorem p5622300007 : Nat.Prime 5622300007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (109, 1), (296441, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p109 (.cons p296441 .nil))))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p468525053 : Nat.Prime 468525053 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (433, 1), (1723, 1)]) (.cons p2 (.cons p157 (.cons p433 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p5622300637 : Nat.Prime 5622300637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (468525053, 1)]) (.cons p2 (.cons p3 (.cons p468525053 .nil))) (by decide +kernel)
private theorem row18744 : Covered 18744 18745 :=
  one (certified_pair (j:=18744) (d:=315) p5622300007 p5622300637 (by decide +kernel))
private theorem p30559237 : Nat.Prime 30559237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (191, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p191 (.cons p199 .nil))))) (by decide +kernel)
private theorem p5622899609 : Nat.Prime 5622899609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (30559237, 1)]) (.cons p2 (.cons p23 (.cons p30559237 .nil))) (by decide +kernel)
private theorem p147397 : Nat.Prime 147397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p173 .nil)))) (by decide +kernel)
private theorem p255586399 : Nat.Prime 255586399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (147397, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p147397 .nil)))) (by decide +kernel)
private theorem p5622900779 : Nat.Prime 5622900779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (255586399, 1)]) (.cons p2 (.cons p11 (.cons p255586399 .nil))) (by decide +kernel)
private theorem row18745 : Covered 18745 18746 :=
  one (certified_pair (j:=18745) (d:=585) p5622899609 p5622900779 (by decide +kernel))
private theorem p385013 : Nat.Prime 385013 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (953, 1)]) (.cons p2 (.cons p101 (.cons p953 .nil))) (by decide +kernel)
private theorem p5623499879 : Nat.Prime 5623499879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (67, 1), (109, 1), (385013, 1)]) (.cons p2 (.cons p67 (.cons p109 (.cons p385013 .nil)))) (by decide +kernel)
private theorem p223403 : Nat.Prime 223403 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (5879, 1)]) (.cons p2 (.cons p19 (.cons p5879 .nil))) (by decide +kernel)
private theorem p5623500317 : Nat.Prime 5623500317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (31, 1), (223403, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p31 (.cons p223403 .nil))))) (by decide +kernel)
private theorem row18746 : Covered 18746 18747 :=
  one (certified_pair (j:=18746) (d:=219) p5623499879 p5623500317 (by decide +kernel))
private theorem p999307 : Nat.Prime 999307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p103 .nil))))) (by decide +kernel)
private theorem p5624099797 : Nat.Prime 5624099797 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (67, 1), (999307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p999307 .nil))))) (by decide +kernel)
private theorem p562973 : Nat.Prime 562973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (487, 1)]) (.cons p2 (.cons p17 (.cons p487 .nil))) (by decide +kernel)
private theorem p5624100271 : Nat.Prime 5624100271 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (37, 1), (562973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p562973 .nil))))) (by decide +kernel)
private theorem row18747 : Covered 18747 18748 :=
  one (certified_pair (j:=18747) (d:=237) p5624099797 p5624100271 (by decide +kernel))
private theorem p164513 : Nat.Prime 164513 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1), (97, 1)]) (.cons p2 (.cons p53 (.cons p97 .nil))) (by decide +kernel)
private theorem p5624699471 : Nat.Prime 5624699471 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (13, 1), (263, 1), (164513, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p263 (.cons p164513 .nil))))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p5624700533 : Nat.Prime 5624700533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (149, 1), (179, 1), (4793, 1)]) (.cons p2 (.cons p11 (.cons p149 (.cons p179 (.cons p4793 .nil))))) (by decide +kernel)
private theorem row18748 : Covered 18748 18749 :=
  one (certified_pair (j:=18748) (d:=531) p5624699471 p5624700533 (by decide +kernel))
private theorem p740951 : Nat.Prime 740951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p73 .nil))))) (by decide +kernel)
private theorem p5625299993 : Nat.Prime 5625299993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (740951, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p740951 .nil)))) (by decide +kernel)
private theorem p51139091 : Nat.Prime 51139091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (127, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p127 (.cons p601 .nil))))) (by decide +kernel)
private theorem p5625300011 : Nat.Prime 5625300011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (51139091, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p51139091 .nil)))) (by decide +kernel)
private theorem row18749 : Covered 18749 18750 :=
  one (certified_pair (j:=18749) (d:=9) p5625299993 p5625300011 (by decide +kernel))
private theorem p77543 : Nat.Prime 77543 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (283, 1)]) (.cons p2 (.cons p137 (.cons p283 .nil))) (by decide +kernel)
private theorem p5625899737 : Nat.Prime 5625899737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (3023, 1), (77543, 1)]) (.cons p2 (.cons p3 (.cons p3023 (.cons p77543 .nil)))) (by decide +kernel)
private theorem p18753001 : Nat.Prime 18753001 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 3), (7, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p187530011 : Nat.Prime 187530011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (18753001, 1)]) (.cons p2 (.cons p5 (.cons p18753001 .nil))) (by decide +kernel)
private theorem p5625900331 : Nat.Prime 5625900331 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (187530011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p187530011 .nil)))) (by decide +kernel)
private theorem row18750 : Covered 18750 18751 :=
  one (certified_pair (j:=18750) (d:=297) p5625899737 p5625900331 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p28547 : Nat.Prime 28547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2039, 1)]) (.cons p2 (.cons p7 (.cons p2039 .nil))) (by decide +kernel)
private theorem p5626499513 : Nat.Prime 5626499513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (71, 1), (347, 1), (28547, 1)]) (.cons p2 (.cons p71 (.cons p347 (.cons p28547 .nil)))) (by decide +kernel)
private theorem p5626500683 : Nat.Prime 5626500683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (37, 1), (293, 1), (761, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p37 (.cons p293 (.cons p761 .nil)))))) (by decide +kernel)
private theorem row18751 : Covered 18751 18752 :=
  one (certified_pair (j:=18751) (d:=585) p5626499513 p5626500683 (by decide +kernel))
private theorem p401935727 : Nat.Prime 401935727 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1), (151, 1), (991, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p151 (.cons p991 .nil))))) (by decide +kernel)
private theorem p5627100179 : Nat.Prime 5627100179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (401935727, 1)]) (.cons p2 (.cons p7 (.cons p401935727 .nil))) (by decide +kernel)
private theorem p351693763 : Nat.Prime 351693763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (47, 1), (9377, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p47 (.cons p9377 .nil)))))) (by decide +kernel)
private theorem p5627100209 : Nat.Prime 5627100209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (351693763, 1)]) (.cons p2 (.cons p351693763 .nil)) (by decide +kernel)
private theorem row18752 : Covered 18752 18753 :=
  one (certified_pair (j:=18752) (d:=15) p5627100179 p5627100209 (by decide +kernel))
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p5627700031 : Nat.Prime 5627700031 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (673, 1), (12119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p673 (.cons p12119 .nil)))))) (by decide +kernel)
private theorem p17987 : Nat.Prime 17987 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p5627700613 : Nat.Prime 5627700613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (2897, 1), (17987, 1)]) (.cons p2 (.cons p3 (.cons p2897 (.cons p17987 .nil)))) (by decide +kernel)
private theorem row18753 : Covered 18753 18754 :=
  one (certified_pair (j:=18753) (d:=291) p5627700031 p5627700613 (by decide +kernel))
private theorem p12941 : Nat.Prime 12941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p647 .nil))) (by decide +kernel)
private theorem p16952711 : Nat.Prime 16952711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (131, 1), (12941, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p12941 .nil)))) (by decide +kernel)
private theorem p5628300053 : Nat.Prime 5628300053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (83, 1), (16952711, 1)]) (.cons p2 (.cons p83 (.cons p16952711 .nil))) (by decide +kernel)
private theorem p16057 : Nat.Prime 16057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p4431733 : Nat.Prime 4431733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (16057, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p16057 .nil)))) (by decide +kernel)
private theorem p5628300911 : Nat.Prime 5628300911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (127, 1), (4431733, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p4431733 .nil)))) (by decide +kernel)
private theorem row18754 : Covered 18754 18755 :=
  one (certified_pair (j:=18754) (d:=429) p5628300053 p5628300911 (by decide +kernel))
private theorem p365513 : Nat.Prime 365513 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (61, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p107 .nil)))) (by decide +kernel)
private theorem p40206431 : Nat.Prime 40206431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11, 1), (365513, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p365513 .nil)))) (by decide +kernel)
private theorem p5628900341 : Nat.Prime 5628900341 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (40206431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p40206431 .nil)))) (by decide +kernel)
private theorem p1407225251 : Nat.Prime 1407225251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (173, 1), (32537, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p32537 .nil)))) (by decide +kernel)
private theorem p2814450503 : Nat.Prime 2814450503 :=
  certified_prime (a:=5) (f:=[(2, 1), (1407225251, 1)]) (.cons p2 (.cons p1407225251 .nil)) (by decide +kernel)
private theorem p5628901007 : Nat.Prime 5628901007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2814450503, 1)]) (.cons p2 (.cons p2814450503 .nil)) (by decide +kernel)
private theorem row18755 : Covered 18755 18756 :=
  one (certified_pair (j:=18755) (d:=333) p5628900341 p5628901007 (by decide +kernel))
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p5629500463 : Nat.Prime 5629500463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (683, 1), (4253, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p683 (.cons p4253 .nil)))))) (by decide +kernel)
private theorem p95467 : Nat.Prime 95467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2273 .nil)))) (by decide +kernel)
private theorem p1718407 : Nat.Prime 1718407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (95467, 1)]) (.cons p2 (.cons p3 (.cons p95467 .nil))) (by decide +kernel)
private theorem p5629501333 : Nat.Prime 5629501333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (1718407, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1718407 .nil))))) (by decide +kernel)
private theorem row18756 : Covered 18756 18757 :=
  one (certified_pair (j:=18756) (d:=435) p5629500463 p5629501333 (by decide +kernel))
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1101781 : Nat.Prime 1101781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (6121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6121 .nil)))) (by decide +kernel)
private theorem p5630100911 : Nat.Prime 5630100911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (73, 1), (1101781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p1101781 .nil))))) (by decide +kernel)
private theorem p18253 : Nat.Prime 18253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p117293779 : Nat.Prime 117293779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1), (18253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p18253 .nil))))) (by decide +kernel)
private theorem p1407525349 : Nat.Prime 1407525349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (117293779, 1)]) (.cons p2 (.cons p3 (.cons p117293779 .nil))) (by decide +kernel)
private theorem p5630101397 : Nat.Prime 5630101397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1407525349, 1)]) (.cons p2 (.cons p1407525349 .nil)) (by decide +kernel)
private theorem row18757 : Covered 18757 18758 :=
  one (certified_pair (j:=18757) (d:=243) p5630100911 p5630101397 (by decide +kernel))
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5630701007 : Nat.Prime 5630701007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (229, 1), (269, 1), (6529, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p269 (.cons p6529 .nil))))) (by decide +kernel)
private theorem p20431 : Nat.Prime 20431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11483 : Nat.Prime 11483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p68899 : Nat.Prime 68899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11483, 1)]) (.cons p2 (.cons p3 (.cons p11483 .nil))) (by decide +kernel)
private theorem p5630701877 : Nat.Prime 5630701877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (20431, 1), (68899, 1)]) (.cons p2 (.cons p20431 (.cons p68899 .nil))) (by decide +kernel)
private theorem row18758 : Covered 18758 18759 :=
  one (certified_pair (j:=18758) (d:=435) p5630701007 p5630701877 (by decide +kernel))
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p5631301513 : Nat.Prime 5631301513 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (5737, 1), (13633, 1)]) (.cons p2 (.cons p3 (.cons p5737 (.cons p13633 .nil)))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p30517 : Nat.Prime 30517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p5631302011 : Nat.Prime 5631302011 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6151, 1), (30517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6151 (.cons p30517 .nil))))) (by decide +kernel)
private theorem row18759 : Covered 18759 18760 :=
  one (certified_pair (j:=18759) (d:=249) p5631301513 p5631302011 (by decide +kernel))
private theorem p278807 : Nat.Prime 278807 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p281595071 : Nat.Prime 281595071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (101, 1), (278807, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p278807 .nil)))) (by decide +kernel)
private theorem p5631901421 : Nat.Prime 5631901421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (281595071, 1)]) (.cons p2 (.cons p5 (.cons p281595071 .nil))) (by decide +kernel)
private theorem p40087 : Nat.Prime 40087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2815951403 : Nat.Prime 2815951403 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (103, 1), (40087, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p103 (.cons p40087 .nil))))) (by decide +kernel)
private theorem p5631902807 : Nat.Prime 5631902807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2815951403, 1)]) (.cons p2 (.cons p2815951403 .nil)) (by decide +kernel)
private theorem row18760 : Covered 18760 18761 :=
  one (certified_pair (j:=18760) (d:=693) p5631901421 p5631902807 (by decide +kernel))
private theorem p64005709 : Nat.Prime 64005709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (37, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p853 .nil))))) (by decide +kernel)
private theorem p1408125599 : Nat.Prime 1408125599 :=
  certified_prime (a:=17) (f:=[(2, 1), (11, 1), (64005709, 1)]) (.cons p2 (.cons p11 (.cons p64005709 .nil))) (by decide +kernel)
private theorem p2816251199 : Nat.Prime 2816251199 :=
  certified_prime (a:=11) (f:=[(2, 1), (1408125599, 1)]) (.cons p2 (.cons p1408125599 .nil)) (by decide +kernel)
private theorem p5632502399 : Nat.Prime 5632502399 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (2816251199, 1)]) (.cons p2 (.cons p2816251199 .nil)) (by decide +kernel)
private theorem p201160807 : Nat.Prime 201160807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (23, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p1721 .nil)))))) (by decide +kernel)
private theorem p5632502597 : Nat.Prime 5632502597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (201160807, 1)]) (.cons p2 (.cons p7 (.cons p201160807 .nil))) (by decide +kernel)
private theorem row18761 : Covered 18761 18762 :=
  one (certified_pair (j:=18761) (d:=99) p5632502399 p5632502597 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p5633102557 : Nat.Prime 5633102557 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 6), (1013, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1013 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p10957 : Nat.Prime 10957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5633103271 : Nat.Prime 5633103271 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (10957, 1), (17137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10957 (.cons p17137 .nil))))) (by decide +kernel)
private theorem row18762 : Covered 18762 18763 :=
  one (certified_pair (j:=18762) (d:=357) p5633102557 p5633103271 (by decide +kernel))
private theorem p320899 : Nat.Prime 320899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p677 .nil)))) (by decide +kernel)
private theorem p13477759 : Nat.Prime 13477759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (320899, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p320899 .nil)))) (by decide +kernel)
private theorem p5633703263 : Nat.Prime 5633703263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (13477759, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p13477759 .nil)))) (by decide +kernel)
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p5633703461 : Nat.Prime 5633703461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (11, 1), (73, 1), (7159, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p73 (.cons p7159 .nil)))))) (by decide +kernel)
private theorem row18763 : Covered 18763 18764 :=
  one (certified_pair (j:=18763) (d:=99) p5633703263 p5633703461 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p59159 : Nat.Prime 59159 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (2689, 1)]) (.cons p2 (.cons p11 (.cons p2689 .nil))) (by decide +kernel)
private theorem p5634303161 : Nat.Prime 5634303161 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (2381, 1), (59159, 1)]) (.cons p2 (.cons p5 (.cons p2381 (.cons p59159 .nil)))) (by decide +kernel)
private theorem p1524433 : Nat.Prime 1524433 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p349 .nil))))) (by decide +kernel)
private theorem p36586393 : Nat.Prime 36586393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1524433, 1)]) (.cons p2 (.cons p3 (.cons p1524433 .nil))) (by decide +kernel)
private theorem p5634304523 : Nat.Prime 5634304523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (36586393, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p36586393 .nil)))) (by decide +kernel)
private theorem row18764 : Covered 18764 18765 :=
  one (certified_pair (j:=18764) (d:=681) p5634303161 p5634304523 (by decide +kernel))
private theorem p5634903541 : Nat.Prime 5634903541 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (373, 1), (35969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p373 (.cons p35969 .nil)))))) (by decide +kernel)
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p37397 : Nat.Prime 37397 :=
  certified_prime (a:=2) (f:=[(2, 2), (9349, 1)]) (.cons p2 (.cons p9349 .nil)) (by decide +kernel)
private theorem p5634905167 : Nat.Prime 5634905167 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (761, 1), (37397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p761 (.cons p37397 .nil))))) (by decide +kernel)
private theorem row18765 : Covered 18765 18766 :=
  one (certified_pair (j:=18765) (d:=813) p5634903541 p5634905167 (by decide +kernel))
private theorem p5635504439 : Nat.Prime 5635504439 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (4409, 1), (639091, 1)]) (.cons p2 (.cons p4409 (.cons p639091 .nil))) (by decide +kernel)
private theorem p5635505357 : Nat.Prime 5635505357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (109, 1), (139, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p109 (.cons p139 (.cons p311 .nil)))))) (by decide +kernel)
private theorem row18766 : Covered 18766 18767 :=
  one (certified_pair (j:=18766) (d:=459) p5635504439 p5635505357 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p37079639 : Nat.Prime 37079639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2801, 1), (6619, 1)]) (.cons p2 (.cons p2801 (.cons p6619 .nil))) (by decide +kernel)
private theorem p5636105129 : Nat.Prime 5636105129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (37079639, 1)]) (.cons p2 (.cons p19 (.cons p37079639 .nil))) (by decide +kernel)
private theorem p402578987 : Nat.Prime 402578987 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (43, 1), (151, 1), (1069, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p151 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p5636105819 : Nat.Prime 5636105819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (402578987, 1)]) (.cons p2 (.cons p7 (.cons p402578987 .nil))) (by decide +kernel)
private theorem row18767 : Covered 18767 18768 :=
  one (certified_pair (j:=18767) (d:=345) p5636105129 p5636105819 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p49549 : Nat.Prime 49549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (4129, 1)]) (.cons p2 (.cons p3 (.cons p4129 .nil))) (by decide +kernel)
private theorem p495491 : Nat.Prime 495491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (49549, 1)]) (.cons p2 (.cons p5 (.cons p49549 .nil))) (by decide +kernel)
private theorem p5636705617 : Nat.Prime 5636705617 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (79, 1), (495491, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p495491 .nil)))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p115781 : Nat.Prime 115781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p827 .nil)))) (by decide +kernel)
private theorem p231563 : Nat.Prime 231563 :=
  certified_prime (a:=2) (f:=[(2, 1), (115781, 1)]) (.cons p2 (.cons p115781 .nil)) (by decide +kernel)
private theorem p5636706547 : Nat.Prime 5636706547 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (4057, 1), (231563, 1)]) (.cons p2 (.cons p3 (.cons p4057 (.cons p231563 .nil)))) (by decide +kernel)
private theorem row18768 : Covered 18768 18769 :=
  one (certified_pair (j:=18768) (d:=465) p5636705617 p5636706547 (by decide +kernel))
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p647371 : Nat.Prime 647371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7193 .nil)))) (by decide +kernel)
private theorem p402664763 : Nat.Prime 402664763 :=
  certified_prime (a:=2) (f:=[(2, 1), (311, 1), (647371, 1)]) (.cons p2 (.cons p311 (.cons p647371 .nil))) (by decide +kernel)
private theorem p5637306683 : Nat.Prime 5637306683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (402664763, 1)]) (.cons p2 (.cons p7 (.cons p402664763 .nil))) (by decide +kernel)
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p5637306761 : Nat.Prime 5637306761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (1193, 1), (6949, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1193 (.cons p6949 .nil))))) (by decide +kernel)
private theorem row18769 : Covered 18769 18770 :=
  one (certified_pair (j:=18769) (d:=39) p5637306683 p5637306761 (by decide +kernel))
private theorem p26759 : Nat.Prime 26759 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (787, 1)]) (.cons p2 (.cons p17 (.cons p787 .nil))) (by decide +kernel)
private theorem p52673 : Nat.Prime 52673 :=
  certified_prime (a:=3) (f:=[(2, 6), (823, 1)]) (.cons p2 (.cons p823 .nil)) (by decide +kernel)
private theorem p5637907229 : Nat.Prime 5637907229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (26759, 1), (52673, 1)]) (.cons p2 (.cons p26759 (.cons p52673 .nil))) (by decide +kernel)
private theorem p24419 : Nat.Prime 24419 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (421, 1)]) (.cons p2 (.cons p29 (.cons p421 .nil))) (by decide +kernel)
private theorem p5637907559 : Nat.Prime 5637907559 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (67, 1), (1723, 1), (24419, 1)]) (.cons p2 (.cons p67 (.cons p1723 (.cons p24419 .nil)))) (by decide +kernel)
private theorem row18770 : Covered 18770 18771 :=
  one (certified_pair (j:=18770) (d:=165) p5637907229 p5637907559 (by decide +kernel))
private theorem p21433 : Nat.Prime 21433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5638507909 : Nat.Prime 5638507909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1993, 1), (21433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1993 (.cons p21433 .nil))))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2909447 : Nat.Prime 2909447 :=
  certified_prime (a:=5) (f:=[(2, 1), (479, 1), (3037, 1)]) (.cons p2 (.cons p479 (.cons p3037 .nil))) (by decide +kernel)
private theorem p5638508287 : Nat.Prime 5638508287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (2909447, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p2909447 .nil))))) (by decide +kernel)
private theorem row18771 : Covered 18771 18772 :=
  one (certified_pair (j:=18771) (d:=189) p5638507909 p5638508287 (by decide +kernel))
private theorem p6257 : Nat.Prime 6257 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p704888593 : Nat.Prime 704888593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2347, 1), (6257, 1)]) (.cons p2 (.cons p3 (.cons p2347 (.cons p6257 .nil)))) (by decide +kernel)
private theorem p2819554373 : Nat.Prime 2819554373 :=
  certified_prime (a:=2) (f:=[(2, 2), (704888593, 1)]) (.cons p2 (.cons p704888593 .nil)) (by decide +kernel)
private theorem p5639108747 : Nat.Prime 5639108747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2819554373, 1)]) (.cons p2 (.cons p2819554373 .nil)) (by decide +kernel)
private theorem p520213 : Nat.Prime 520213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p563 .nil))))) (by decide +kernel)
private theorem p5639108921 : Nat.Prime 5639108921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (271, 1), (520213, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p520213 .nil)))) (by decide +kernel)
private theorem row18772 : Covered 18772 18773 :=
  one (certified_pair (j:=18772) (d:=87) p5639108747 p5639108921 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p21859 : Nat.Prime 21859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p5639709437 : Nat.Prime 5639709437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (53, 1), (1217, 1), (21859, 1)]) (.cons p2 (.cons p53 (.cons p1217 (.cons p21859 .nil)))) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p2904073 : Nat.Prime 2904073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (5261, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5261 .nil)))) (by decide +kernel)
private theorem p5639709767 : Nat.Prime 5639709767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (971, 1), (2904073, 1)]) (.cons p2 (.cons p971 (.cons p2904073 .nil))) (by decide +kernel)
private theorem row18773 : Covered 18773 18774 :=
  one (certified_pair (j:=18773) (d:=165) p5639709437 p5639709767 (by decide +kernel))
private theorem p23431 : Nat.Prime 23431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 .nil))))) (by decide +kernel)
private theorem p5640310321 : Nat.Prime 5640310321 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (59, 1), (23431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p59 (.cons p23431 .nil)))))) (by decide +kernel)
private theorem p5640310483 : Nat.Prime 5640310483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (983, 1), (20347, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p983 (.cons p20347 .nil))))) (by decide +kernel)
private theorem row18774 : Covered 18774 18775 :=
  one (certified_pair (j:=18774) (d:=81) p5640310321 p5640310483 (by decide +kernel))
private theorem p345221 : Nat.Prime 345221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (41, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p421 .nil)))) (by decide +kernel)
private theorem p5640911141 : Nat.Prime 5640911141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (43, 1), (345221, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p345221 .nil))))) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p311687 : Nat.Prime 311687 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (1543, 1)]) (.cons p2 (.cons p101 (.cons p1543 .nil))) (by decide +kernel)
private theorem p5640911327 : Nat.Prime 5640911327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (9049, 1), (311687, 1)]) (.cons p2 (.cons p9049 (.cons p311687 .nil))) (by decide +kernel)
private theorem row18775 : Covered 18775 18776 :=
  one (certified_pair (j:=18775) (d:=93) p5640911141 p5640911327 (by decide +kernel))
private theorem p141037781 : Nat.Prime 141037781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 2), (1877, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p1877 .nil))))) (by decide +kernel)
private theorem p2820755621 : Nat.Prime 2820755621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (141037781, 1)]) (.cons p2 (.cons p5 (.cons p141037781 .nil))) (by decide +kernel)
private theorem p5641511243 : Nat.Prime 5641511243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2820755621, 1)]) (.cons p2 (.cons p2820755621 .nil)) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p87721 : Nat.Prime 87721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p5641512953 : Nat.Prime 5641512953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (8039, 1), (87721, 1)]) (.cons p2 (.cons p8039 (.cons p87721 .nil))) (by decide +kernel)
private theorem row18776 : Covered 18776 18777 :=
  one (certified_pair (j:=18776) (d:=855) p5641511243 p5641512953 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p135283 : Nat.Prime 135283 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (3221, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3221 .nil)))) (by decide +kernel)
private theorem p5642112799 : Nat.Prime 5642112799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (331, 1), (135283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 (.cons p135283 .nil))))) (by decide +kernel)
private theorem p5642113189 : Nat.Prime 5642113189 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (151, 1), (223, 1), (13963, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p223 (.cons p13963 .nil))))) (by decide +kernel)
private theorem row18777 : Covered 18777 18778 :=
  one (certified_pair (j:=18777) (d:=195) p5642112799 p5642113189 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p25537 : Nat.Prime 25537 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p102149 : Nat.Prime 102149 :=
  certified_prime (a:=2) (f:=[(2, 2), (25537, 1)]) (.cons p2 (.cons p25537 .nil)) (by decide +kernel)
private theorem p2042981 : Nat.Prime 2042981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (102149, 1)]) (.cons p2 (.cons p5 (.cons p102149 .nil))) (by decide +kernel)
private theorem p5642713523 : Nat.Prime 5642713523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1381, 1), (2042981, 1)]) (.cons p2 (.cons p1381 (.cons p2042981 .nil))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p14969 : Nat.Prime 14969 :=
  certified_prime (a:=3) (f:=[(2, 3), (1871, 1)]) (.cons p2 (.cons p1871 .nil)) (by decide +kernel)
private theorem p70533929 : Nat.Prime 70533929 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (31, 1), (14969, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p14969 .nil)))) (by decide +kernel)
private theorem p5642714321 : Nat.Prime 5642714321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (70533929, 1)]) (.cons p2 (.cons p5 (.cons p70533929 .nil))) (by decide +kernel)
private theorem row18778 : Covered 18778 18779 :=
  one (certified_pair (j:=18778) (d:=399) p5642713523 p5642714321 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p23209 : Nat.Prime 23209 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p967 .nil))) (by decide +kernel)
private theorem p403093913 : Nat.Prime 403093913 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (167, 1), (23209, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p23209 .nil)))) (by decide +kernel)
private theorem p5643314783 : Nat.Prime 5643314783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (403093913, 1)]) (.cons p2 (.cons p7 (.cons p403093913 .nil))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5643314981 : Nat.Prime 5643314981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (433, 1), (443, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p443 (.cons p1471 .nil))))) (by decide +kernel)
private theorem row18779 : Covered 18779 18780 :=
  one (certified_pair (j:=18779) (d:=99) p5643314783 p5643314981 (by decide +kernel))
private theorem p8081 : Nat.Prime 8081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p5643915859 : Nat.Prime 5643915859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (241, 1), (8081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p241 (.cons p8081 .nil)))))) (by decide +kernel)
private theorem p695749 : Nat.Prime 695749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (37, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1567 .nil)))) (by decide +kernel)
private theorem p5643915889 : Nat.Prime 5643915889 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (13, 2), (695749, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p695749 .nil)))) (by decide +kernel)
private theorem row18780 : Covered 18780 18781 :=
  one (certified_pair (j:=18780) (d:=15) p5643915859 p5643915889 (by decide +kernel))
private theorem p52361 : Nat.Prime 52361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p2822257901 : Nat.Prime 2822257901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 2), (11, 1), (52361, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p52361 .nil))))) (by decide +kernel)
private theorem p5644515803 : Nat.Prime 5644515803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2822257901, 1)]) (.cons p2 (.cons p2822257901 .nil)) (by decide +kernel)
private theorem p26893 : Nat.Prime 26893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p705564749 : Nat.Prime 705564749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (937, 1), (26893, 1)]) (.cons p2 (.cons p7 (.cons p937 (.cons p26893 .nil)))) (by decide +kernel)
private theorem p5644517993 : Nat.Prime 5644517993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (705564749, 1)]) (.cons p2 (.cons p705564749 .nil)) (by decide +kernel)
private theorem row18781 : Covered 18781 18782 :=
  one (certified_pair (j:=18781) (d:=1095) p5644515803 p5644517993 (by decide +kernel))
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p352819871 : Nat.Prime 352819871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (13, 1), (17, 2), (9391, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p9391 .nil))))) (by decide +kernel)
private theorem p2822558969 : Nat.Prime 2822558969 :=
  certified_prime (a:=3) (f:=[(2, 3), (352819871, 1)]) (.cons p2 (.cons p352819871 .nil)) (by decide +kernel)
private theorem p5645117939 : Nat.Prime 5645117939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2822558969, 1)]) (.cons p2 (.cons p2822558969 .nil)) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5645117969 : Nat.Prime 5645117969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (811, 1), (3271, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p811 (.cons p3271 .nil))))) (by decide +kernel)
private theorem row18782 : Covered 18782 18783 :=
  one (certified_pair (j:=18782) (d:=15) p5645117939 p5645117969 (by decide +kernel))
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p137909 : Nat.Prime 137909 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1499, 1)]) (.cons p2 (.cons p23 (.cons p1499 .nil))) (by decide +kernel)
private theorem p5645718643 : Nat.Prime 5645718643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (6823, 1), (137909, 1)]) (.cons p2 (.cons p3 (.cons p6823 (.cons p137909 .nil)))) (by decide +kernel)
private theorem p14767 : Nat.Prime 14767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p5645719441 : Nat.Prime 5645719441 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 4), (5, 1), (59, 1), (14767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p14767 .nil))))) (by decide +kernel)
private theorem row18783 : Covered 18783 18784 :=
  one (certified_pair (j:=18783) (d:=399) p5645718643 p5645719441 (by decide +kernel))
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p19577 : Nat.Prime 19577 :=
  certified_prime (a:=3) (f:=[(2, 3), (2447, 1)]) (.cons p2 (.cons p2447 .nil)) (by decide +kernel)
private theorem p5646320033 : Nat.Prime 5646320033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (9013, 1), (19577, 1)]) (.cons p2 (.cons p9013 (.cons p19577 .nil))) (by decide +kernel)
private theorem p43433233 : Nat.Prime 43433233 :=
  certified_prime (a:=35) (f:=[(2, 4), (3, 1), (17, 2), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p101 .nil))))) (by decide +kernel)
private theorem p5646320291 : Nat.Prime 5646320291 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (43433233, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43433233 .nil)))) (by decide +kernel)
private theorem row18784 : Covered 18784 18785 :=
  one (certified_pair (j:=18784) (d:=129) p5646320033 p5646320291 (by decide +kernel))
private theorem p86857 : Nat.Prime 86857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p5646920999 : Nat.Prime 5646920999 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (32507, 1), (86857, 1)]) (.cons p2 (.cons p32507 (.cons p86857 .nil))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5646921629 : Nat.Prime 5646921629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (337, 1), (1861, 1), (2251, 1)]) (.cons p2 (.cons p337 (.cons p1861 (.cons p2251 .nil)))) (by decide +kernel)
private theorem row18785 : Covered 18785 18786 :=
  one (certified_pair (j:=18785) (d:=315) p5646920999 p5646921629 (by decide +kernel))
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p140339 : Nat.Prime 140339 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (6379, 1)]) (.cons p2 (.cons p11 (.cons p6379 .nil))) (by decide +kernel)
private theorem p5647522039 : Nat.Prime 5647522039 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (19, 1), (353, 1), (140339, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p353 (.cons p140339 .nil))))) (by decide +kernel)
private theorem p470626913 : Nat.Prime 470626913 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (17, 1), (73, 1), (1693, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p73 (.cons p1693 .nil))))) (by decide +kernel)
private theorem p5647522957 : Nat.Prime 5647522957 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (470626913, 1)]) (.cons p2 (.cons p3 (.cons p470626913 .nil))) (by decide +kernel)
private theorem row18786 : Covered 18786 18787 :=
  one (certified_pair (j:=18786) (d:=459) p5647522039 p5647522957 (by decide +kernel))
private theorem p5682217 : Nat.Prime 5682217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (19, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p733 .nil))))) (by decide +kernel)
private theorem p5648123699 : Nat.Prime 5648123699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (5682217, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p5682217 .nil)))) (by decide +kernel)
private theorem p27154441 : Nat.Prime 27154441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (5, 1), (17, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5648123729 : Nat.Prime 5648123729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (27154441, 1)]) (.cons p2 (.cons p13 (.cons p27154441 .nil))) (by decide +kernel)
private theorem row18787 : Covered 18787 18788 :=
  one (certified_pair (j:=18787) (d:=15) p5648123699 p5648123729 (by decide +kernel))
private theorem p179953 : Nat.Prime 179953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p163 .nil)))) (by decide +kernel)
private theorem p5648724671 : Nat.Prime 5648724671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (73, 1), (179953, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p73 (.cons p179953 .nil))))) (by decide +kernel)
private theorem p246497 : Nat.Prime 246497 :=
  certified_prime (a:=3) (f:=[(2, 5), (7703, 1)]) (.cons p2 (.cons p7703 .nil)) (by decide +kernel)
private theorem p5648725253 : Nat.Prime 5648725253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (337, 1), (246497, 1)]) (.cons p2 (.cons p17 (.cons p337 (.cons p246497 .nil)))) (by decide +kernel)
private theorem row18788 : Covered 18788 18789 :=
  one (certified_pair (j:=18788) (d:=291) p5648724671 p5648725253 (by decide +kernel))
private theorem p347437 : Nat.Prime 347437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (3217, 1)]) (.cons p2 (.cons p3 (.cons p3217 .nil))) (by decide +kernel)
private theorem p5649325621 : Nat.Prime 5649325621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (271, 1), (347437, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 (.cons p347437 .nil))))) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p143333 : Nat.Prime 143333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (5119, 1)]) (.cons p2 (.cons p7 (.cons p5119 .nil))) (by decide +kernel)
private theorem p5649326863 : Nat.Prime 5649326863 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (6569, 1), (143333, 1)]) (.cons p2 (.cons p3 (.cons p6569 (.cons p143333 .nil)))) (by decide +kernel)
private theorem row18789 : Covered 18789 18790 :=
  one (certified_pair (j:=18789) (d:=621) p5649325621 p5649326863 (by decide +kernel))
private theorem p36191 : Nat.Prime 36191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p72383 : Nat.Prime 72383 :=
  certified_prime (a:=5) (f:=[(2, 1), (36191, 1)]) (.cons p2 (.cons p36191 .nil)) (by decide +kernel)
private theorem p5649927449 : Nat.Prime 5649927449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (887, 1), (72383, 1)]) (.cons p2 (.cons p11 (.cons p887 (.cons p72383 .nil)))) (by decide +kernel)
private theorem p21589 : Nat.Prime 21589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p32713 : Nat.Prime 32713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2824963829 : Nat.Prime 2824963829 :=
  certified_prime (a:=2) (f:=[(2, 2), (21589, 1), (32713, 1)]) (.cons p2 (.cons p21589 (.cons p32713 .nil))) (by decide +kernel)
private theorem p5649927659 : Nat.Prime 5649927659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2824963829, 1)]) (.cons p2 (.cons p2824963829 .nil)) (by decide +kernel)
private theorem row18790 : Covered 18790 18791 :=
  one (certified_pair (j:=18790) (d:=105) p5649927449 p5649927659 (by decide +kernel))
private theorem p57658457 : Nat.Prime 57658457 :=
  certified_prime (a:=3) (f:=[(2, 3), (577, 1), (12491, 1)]) (.cons p2 (.cons p577 (.cons p12491 .nil))) (by decide +kernel)
private theorem p5650528787 : Nat.Prime 5650528787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (57658457, 1)]) (.cons p2 (.cons p7 (.cons p57658457 .nil))) (by decide +kernel)
private theorem p581809 : Nat.Prime 581809 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (17, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5650529009 : Nat.Prime 5650529009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (607, 1), (581809, 1)]) (.cons p2 (.cons p607 (.cons p581809 .nil))) (by decide +kernel)
private theorem row18791 : Covered 18791 18792 :=
  one (certified_pair (j:=18791) (d:=111) p5650528787 p5650529009 (by decide +kernel))
private theorem p36225193 : Nat.Prime 36225193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (241, 1), (6263, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p6263 .nil)))) (by decide +kernel)
private theorem p5651130109 : Nat.Prime 5651130109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (36225193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p36225193 .nil)))) (by decide +kernel)
private theorem p201251 : Nat.Prime 201251 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2415013 : Nat.Prime 2415013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (201251, 1)]) (.cons p2 (.cons p3 (.cons p201251 .nil))) (by decide +kernel)
private theorem p313951691 : Nat.Prime 313951691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (2415013, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2415013 .nil)))) (by decide +kernel)
private theorem p5651130439 : Nat.Prime 5651130439 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (313951691, 1)]) (.cons p2 (.cons p3 (.cons p313951691 .nil))) (by decide +kernel)
private theorem row18792 : Covered 18792 18793 :=
  one (certified_pair (j:=18792) (d:=165) p5651130109 p5651130439 (by decide +kernel))
private theorem p11597 : Nat.Prime 11597 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p223 .nil))) (by decide +kernel)
private theorem p1809133 : Nat.Prime 1809133 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (13, 1), (11597, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11597 .nil)))) (by decide +kernel)
private theorem p5651731493 : Nat.Prime 5651731493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (71, 1), (1809133, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p1809133 .nil)))) (by decide +kernel)
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p101833 : Nat.Prime 101833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4243, 1)]) (.cons p2 (.cons p3 (.cons p4243 .nil))) (by decide +kernel)
private theorem p15274951 : Nat.Prime 15274951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (101833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101833 .nil)))) (by decide +kernel)
private theorem p5651731871 : Nat.Prime 5651731871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (15274951, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p15274951 .nil)))) (by decide +kernel)
private theorem row18793 : Covered 18793 18794 :=
  one (certified_pair (j:=18793) (d:=189) p5651731493 p5651731871 (by decide +kernel))
private theorem p58537 : Nat.Prime 58537 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p33249017 : Nat.Prime 33249017 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (58537, 1)]) (.cons p2 (.cons p71 (.cons p58537 .nil))) (by decide +kernel)
private theorem p5652332891 : Nat.Prime 5652332891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (33249017, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p33249017 .nil)))) (by decide +kernel)
private theorem p420811 : Nat.Prime 420811 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem p5652333353 : Nat.Prime 5652333353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (73, 1), (420811, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p420811 .nil)))) (by decide +kernel)
private theorem row18794 : Covered 18794 18795 :=
  one (certified_pair (j:=18794) (d:=231) p5652332891 p5652333353 (by decide +kernel))
private theorem p135601 : Nat.Prime 135601 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p5652934489 : Nat.Prime 5652934489 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 3), (193, 1), (135601, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p135601 .nil)))) (by decide +kernel)
private theorem p10259 : Nat.Prime 10259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p23 (.cons p223 .nil))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p91837 : Nat.Prime 91837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2551, 1)]) (.cons p2 (.cons p3 (.cons p2551 .nil))) (by decide +kernel)
private theorem p5652934699 : Nat.Prime 5652934699 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (10259, 1), (91837, 1)]) (.cons p2 (.cons p3 (.cons p10259 (.cons p91837 .nil)))) (by decide +kernel)
private theorem row18795 : Covered 18795 18796 :=
  one (certified_pair (j:=18795) (d:=105) p5652934489 p5652934699 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5653535969 : Nat.Prime 5653535969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (31, 1), (761, 1), (7489, 1)]) (.cons p2 (.cons p31 (.cons p761 (.cons p7489 .nil)))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p773821 : Nat.Prime 773821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p5653536227 : Nat.Prime 5653536227 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (281, 1), (773821, 1)]) (.cons p2 (.cons p13 (.cons p281 (.cons p773821 .nil)))) (by decide +kernel)
private theorem row18796 : Covered 18796 18797 :=
  one (certified_pair (j:=18796) (d:=129) p5653535969 p5653536227 (by decide +kernel))
private theorem p398347 : Nat.Prime 398347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p5654137319 : Nat.Prime 5654137319 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (47, 1), (151, 1), (398347, 1)]) (.cons p2 (.cons p47 (.cons p151 (.cons p398347 .nil)))) (by decide +kernel)
private theorem p48847 : Nat.Prime 48847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p1413534487 : Nat.Prime 1413534487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (53, 1), (48847, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53 (.cons p48847 .nil)))))) (by decide +kernel)
private theorem p5654137949 : Nat.Prime 5654137949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1413534487, 1)]) (.cons p2 (.cons p1413534487 .nil)) (by decide +kernel)
private theorem row18797 : Covered 18797 18798 :=
  one (certified_pair (j:=18797) (d:=315) p5654137319 p5654137949 (by decide +kernel))
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p64997 : Nat.Prime 64997 :=
  certified_prime (a:=2) (f:=[(2, 2), (16249, 1)]) (.cons p2 (.cons p16249 .nil)) (by decide +kernel)
private theorem p5654739001 : Nat.Prime 5654739001 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 3), (29, 1), (64997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p64997 .nil))))) (by decide +kernel)
private theorem p24165553 : Nat.Prime 24165553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (241, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p5654739403 : Nat.Prime 5654739403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (24165553, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p24165553 .nil)))) (by decide +kernel)
private theorem row18798 : Covered 18798 18799 :=
  one (certified_pair (j:=18798) (d:=201) p5654739001 p5654739403 (by decide +kernel))
private theorem p245863 : Nat.Prime 245863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5655340727 : Nat.Prime 5655340727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (53, 1), (245863, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p53 (.cons p245863 .nil))))) (by decide +kernel)
private theorem p45587 : Nat.Prime 45587 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (991, 1)]) (.cons p2 (.cons p23 (.cons p991 .nil))) (by decide +kernel)
private theorem p1413835219 : Nat.Prime 1413835219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1723, 1), (45587, 1)]) (.cons p2 (.cons p3 (.cons p1723 (.cons p45587 .nil)))) (by decide +kernel)
private theorem p5655340877 : Nat.Prime 5655340877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1413835219, 1)]) (.cons p2 (.cons p1413835219 .nil)) (by decide +kernel)
private theorem row18799 : Covered 18799 18800 :=
  one (certified_pair (j:=18799) (d:=75) p5655340727 p5655340877 (by decide +kernel))
private theorem p5655942269 : Nat.Prime 5655942269 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (19, 1), (29, 1), (1129, 1), (2273, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p1129 (.cons p2273 .nil))))) (by decide +kernel)
private theorem p858001 : Nat.Prime 858001 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p1413985649 : Nat.Prime 1413985649 :=
  certified_prime (a:=3) (f:=[(2, 4), (103, 1), (858001, 1)]) (.cons p2 (.cons p103 (.cons p858001 .nil))) (by decide +kernel)
private theorem p2827971299 : Nat.Prime 2827971299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1413985649, 1)]) (.cons p2 (.cons p1413985649 .nil)) (by decide +kernel)
private theorem p5655942599 : Nat.Prime 5655942599 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (2827971299, 1)]) (.cons p2 (.cons p2827971299 .nil)) (by decide +kernel)
private theorem row18800 : Covered 18800 18801 :=
  one (certified_pair (j:=18800) (d:=165) p5655942269 p5655942599 (by decide +kernel))
private theorem p65881 : Nat.Prime 65881 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p942757111 : Nat.Prime 942757111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (53, 1), (65881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p65881 .nil))))) (by decide +kernel)
private theorem p5656542667 : Nat.Prime 5656542667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (942757111, 1)]) (.cons p2 (.cons p3 (.cons p942757111 .nil))) (by decide +kernel)
private theorem p235689397 : Nat.Prime 235689397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (47, 1), (509, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p509 (.cons p821 .nil))))) (by decide +kernel)
private theorem p5656545529 : Nat.Prime 5656545529 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (235689397, 1)]) (.cons p2 (.cons p3 (.cons p235689397 .nil))) (by decide +kernel)
private theorem row18801 : Covered 18801 18802 :=
  one (certified_pair (j:=18801) (d:=1431) p5656542667 p5656545529 (by decide +kernel))
private theorem p13907 : Nat.Prime 13907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p17 (.cons p409 .nil))) (by decide +kernel)
private theorem p5657145089 : Nat.Prime 5657145089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (7, 1), (227, 1), (13907, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p13907 .nil)))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2828573249 : Nat.Prime 2828573249 :=
  certified_prime (a:=3) (f:=[(2, 6), (107, 1), (317, 1), (1303, 1)]) (.cons p2 (.cons p107 (.cons p317 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p5657146499 : Nat.Prime 5657146499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2828573249, 1)]) (.cons p2 (.cons p2828573249 .nil)) (by decide +kernel)
private theorem row18802 : Covered 18802 18803 :=
  one (certified_pair (j:=18802) (d:=705) p5657145089 p5657146499 (by decide +kernel))
private theorem p1034323 : Nat.Prime 1034323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p211 .nil))))) (by decide +kernel)
private theorem p5657746811 : Nat.Prime 5657746811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (547, 1), (1034323, 1)]) (.cons p2 (.cons p5 (.cons p547 (.cons p1034323 .nil)))) (by decide +kernel)
private theorem p71429 : Nat.Prime 71429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2551, 1)]) (.cons p2 (.cons p7 (.cons p2551 .nil))) (by decide +kernel)
private theorem p5657748233 : Nat.Prime 5657748233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (9901, 1), (71429, 1)]) (.cons p2 (.cons p9901 (.cons p71429 .nil))) (by decide +kernel)
private theorem row18803 : Covered 18803 18804 :=
  one (certified_pair (j:=18803) (d:=711) p5657746811 p5657748233 (by decide +kernel))
private theorem p85732561 : Nat.Prime 85732561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (19, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2089 .nil))))) (by decide +kernel)
private theorem p5658349027 : Nat.Prime 5658349027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (85732561, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p85732561 .nil)))) (by decide +kernel)
private theorem p52957 : Nat.Prime 52957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1471, 1)]) (.cons p2 (.cons p3 (.cons p1471 .nil))) (by decide +kernel)
private theorem p5658349537 : Nat.Prime 5658349537 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 2), (7, 1), (53, 1), (52957, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p52957 .nil))))) (by decide +kernel)
private theorem row18804 : Covered 18804 18805 :=
  one (certified_pair (j:=18804) (d:=255) p5658349027 p5658349537 (by decide +kernel))
private theorem p13679 : Nat.Prime 13679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p1750913 : Nat.Prime 1750913 :=
  certified_prime (a:=3) (f:=[(2, 7), (13679, 1)]) (.cons p2 (.cons p13679 .nil)) (by decide +kernel)
private theorem p2829475409 : Nat.Prime 2829475409 :=
  certified_prime (a:=3) (f:=[(2, 4), (101, 1), (1750913, 1)]) (.cons p2 (.cons p101 (.cons p1750913 .nil))) (by decide +kernel)
private theorem p5658950819 : Nat.Prime 5658950819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2829475409, 1)]) (.cons p2 (.cons p2829475409 .nil)) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p83891 : Nat.Prime 83891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8389, 1)]) (.cons p2 (.cons p5 (.cons p8389 .nil))) (by decide +kernel)
private theorem p176842229 : Nat.Prime 176842229 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (31, 1), (83891, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p83891 .nil)))) (by decide +kernel)
private theorem p5658951329 : Nat.Prime 5658951329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (176842229, 1)]) (.cons p2 (.cons p176842229 .nil)) (by decide +kernel)
private theorem row18805 : Covered 18805 18806 :=
  one (certified_pair (j:=18805) (d:=255) p5658950819 p5658951329 (by decide +kernel))
private theorem p11047 : Nat.Prime 11047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p44189 : Nat.Prime 44189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11047, 1)]) (.cons p2 (.cons p11047 .nil)) (by decide +kernel)
private theorem p3446743 : Nat.Prime 3446743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (44189, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p44189 .nil)))) (by decide +kernel)
private theorem p5659552007 : Nat.Prime 5659552007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (821, 1), (3446743, 1)]) (.cons p2 (.cons p821 (.cons p3446743 .nil))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p5659553789 : Nat.Prime 5659553789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (23, 1), (89, 1), (5197, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 (.cons p89 (.cons p5197 .nil)))))) (by decide +kernel)
private theorem row18806 : Covered 18806 18807 :=
  one (certified_pair (j:=18806) (d:=891) p5659552007 p5659553789 (by decide +kernel))
private theorem p792073 : Nat.Prime 792073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (19, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p193 .nil)))) (by decide +kernel)
private theorem p5660153659 : Nat.Prime 5660153659 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (397, 1), (792073, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p792073 .nil)))) (by decide +kernel)
private theorem p13872931 : Nat.Prime 13872931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (163, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p2837 .nil))))) (by decide +kernel)
private theorem p5660155849 : Nat.Prime 5660155849 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (13872931, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p13872931 .nil)))) (by decide +kernel)
private theorem row18807 : Covered 18807 18808 :=
  one (certified_pair (j:=18807) (d:=1095) p5660153659 p5660155849 (by decide +kernel))
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p5593633 : Nat.Prime 5593633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5297 .nil)))) (by decide +kernel)
private theorem p5660756597 : Nat.Prime 5660756597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (5593633, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p5593633 .nil)))) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p52387 : Nat.Prime 52387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8731, 1)]) (.cons p2 (.cons p3 (.cons p8731 .nil))) (by decide +kernel)
private theorem p209549 : Nat.Prime 209549 :=
  certified_prime (a:=2) (f:=[(2, 2), (52387, 1)]) (.cons p2 (.cons p52387 .nil)) (by decide +kernel)
private theorem p5660756687 : Nat.Prime 5660756687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (1039, 1), (209549, 1)]) (.cons p2 (.cons p13 (.cons p1039 (.cons p209549 .nil)))) (by decide +kernel)
private theorem row18808 : Covered 18808 18809 :=
  one (certified_pair (j:=18808) (d:=45) p5660756597 p5660756687 (by decide +kernel))
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p14867 : Nat.Prime 14867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7433, 1)]) (.cons p2 (.cons p7433 .nil)) (by decide +kernel)
private theorem p1189361 : Nat.Prime 1189361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (14867, 1)]) (.cons p2 (.cons p5 (.cons p14867 .nil))) (by decide +kernel)
private theorem p5661358361 : Nat.Prime 5661358361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (17, 1), (1189361, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1189361 .nil))))) (by decide +kernel)
private theorem p20533 : Nat.Prime 20533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2830679381 : Nat.Prime 2830679381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (113, 1), (20533, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p113 (.cons p20533 .nil))))) (by decide +kernel)
private theorem p5661358763 : Nat.Prime 5661358763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2830679381, 1)]) (.cons p2 (.cons p2830679381 .nil)) (by decide +kernel)
private theorem row18809 : Covered 18809 18810 :=
  one (certified_pair (j:=18809) (d:=201) p5661358361 p5661358763 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p5661960331 : Nat.Prime 5661960331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (277, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p277 (.cons p3083 .nil))))))) (by decide +kernel)
private theorem p129127 : Nat.Prime 129127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (21521, 1)]) (.cons p2 (.cons p3 (.cons p21521 .nil))) (by decide +kernel)
private theorem p5661960697 : Nat.Prime 5661960697 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 3), (7, 1), (29, 1), (129127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p129127 .nil))))) (by decide +kernel)
private theorem row18810 : Covered 18810 18811 :=
  one (certified_pair (j:=18810) (d:=183) p5661960331 p5661960697 (by decide +kernel))
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7610971 : Nat.Prime 7610971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p4159 .nil))))) (by decide +kernel)
private theorem p1415640607 : Nat.Prime 1415640607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (7610971, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p7610971 .nil)))) (by decide +kernel)
private theorem p5662562429 : Nat.Prime 5662562429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1415640607, 1)]) (.cons p2 (.cons p1415640607 .nil)) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p179161 : Nat.Prime 179161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p5662562567 : Nat.Prime 5662562567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (15803, 1), (179161, 1)]) (.cons p2 (.cons p15803 (.cons p179161 .nil))) (by decide +kernel)
private theorem row18811 : Covered 18811 18812 :=
  one (certified_pair (j:=18811) (d:=69) p5662562429 p5662562567 (by decide +kernel))
private theorem p8087 : Nat.Prime 8087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p311 .nil))) (by decide +kernel)
private theorem p5663164361 : Nat.Prime 5663164361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (41, 1), (61, 1), (8087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p61 (.cons p8087 .nil)))))) (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p123953 : Nat.Prime 123953 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (127, 1)]) (.cons p2 (.cons p61 (.cons p127 .nil))) (by decide +kernel)
private theorem p2831582333 : Nat.Prime 2831582333 :=
  certified_prime (a:=2) (f:=[(2, 2), (5711, 1), (123953, 1)]) (.cons p2 (.cons p5711 (.cons p123953 .nil))) (by decide +kernel)
private theorem p5663164667 : Nat.Prime 5663164667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2831582333, 1)]) (.cons p2 (.cons p2831582333 .nil)) (by decide +kernel)
private theorem row18812 : Covered 18812 18813 :=
  one (certified_pair (j:=18812) (d:=153) p5663164361 p5663164667 (by decide +kernel))
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p16187 : Nat.Prime 16187 :=
  certified_prime (a:=2) (f:=[(2, 1), (8093, 1)]) (.cons p2 (.cons p8093 .nil)) (by decide +kernel)
private theorem p5663766553 : Nat.Prime 5663766553 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (61, 1), (239, 1), (16187, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p239 (.cons p16187 .nil))))) (by decide +kernel)
private theorem p2451847 : Nat.Prime 2451847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (109, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p109 (.cons p163 .nil))))) (by decide +kernel)
private theorem p5663766571 : Nat.Prime 5663766571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (2451847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p2451847 .nil)))))) (by decide +kernel)
private theorem row18813 : Covered 18813 18814 :=
  one (certified_pair (j:=18813) (d:=9) p5663766553 p5663766571 (by decide +kernel))
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2832183743 : Nat.Prime 2832183743 :=
  certified_prime (a:=5) (f:=[(2, 1), (389, 1), (619, 1), (5881, 1)]) (.cons p2 (.cons p389 (.cons p619 (.cons p5881 .nil)))) (by decide +kernel)
private theorem p5664367487 : Nat.Prime 5664367487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2832183743, 1)]) (.cons p2 (.cons p2832183743 .nil)) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p5664369797 : Nat.Prime 5664369797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (179, 1), (2099, 1), (3769, 1)]) (.cons p2 (.cons p179 (.cons p2099 (.cons p3769 .nil)))) (by decide +kernel)
private theorem row18814 : Covered 18814 18815 :=
  one (certified_pair (j:=18814) (d:=1155) p5664367487 p5664369797 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p5664970739 : Nat.Prime 5664970739 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (41, 1), (2161, 1), (4567, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p2161 (.cons p4567 .nil))))) (by decide +kernel)
private theorem p460417 : Nat.Prime 460417 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5664970769 : Nat.Prime 5664970769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (769, 1), (460417, 1)]) (.cons p2 (.cons p769 (.cons p460417 .nil))) (by decide +kernel)
private theorem row18815 : Covered 18815 18816 :=
  one (certified_pair (j:=18815) (d:=15) p5664970739 p5664970769 (by decide +kernel))
private theorem p964517 : Nat.Prime 964517 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 3), (19, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5665572859 : Nat.Prime 5665572859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (89, 1), (964517, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p964517 .nil))))) (by decide +kernel)
private theorem p8669 : Nat.Prime 8669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p5665572937 : Nat.Prime 5665572937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (313, 1), (8669, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p313 (.cons p8669 .nil))))) (by decide +kernel)
private theorem row18816 : Covered 18816 18817 :=
  one (certified_pair (j:=18816) (d:=39) p5665572859 p5665572937 (by decide +kernel))
private theorem p257553409 : Nat.Prime 257553409 :=
  certified_prime (a:=41) (f:=[(2, 10), (3, 1), (7, 2), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p59 .nil))))) (by decide +kernel)
private theorem p5666174999 : Nat.Prime 5666174999 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (257553409, 1)]) (.cons p2 (.cons p11 (.cons p257553409 .nil))) (by decide +kernel)
private theorem p19937 : Nat.Prime 19937 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p89 .nil))) (by decide +kernel)
private theorem p5666175149 : Nat.Prime 5666175149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (227, 1), (313, 1), (19937, 1)]) (.cons p2 (.cons p227 (.cons p313 (.cons p19937 .nil)))) (by decide +kernel)
private theorem row18817 : Covered 18817 18818 :=
  one (certified_pair (j:=18817) (d:=75) p5666174999 p5666175149 (by decide +kernel))
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p294991 : Nat.Prime 294991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (9833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9833 .nil)))) (by decide +kernel)
private theorem p5666777111 : Nat.Prime 5666777111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (113, 1), (294991, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p113 (.cons p294991 .nil))))) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p202384909 : Nat.Prime 202384909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (73, 1), (7001, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p7001 .nil))))) (by decide +kernel)
private theorem p5666777453 : Nat.Prime 5666777453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (202384909, 1)]) (.cons p2 (.cons p7 (.cons p202384909 .nil))) (by decide +kernel)
private theorem row18818 : Covered 18818 18819 :=
  one (certified_pair (j:=18818) (d:=171) p5666777111 p5666777453 (by decide +kernel))
private theorem p5667379453 : Nat.Prime 5667379453 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (31, 1), (719, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p719 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5667379591 : Nat.Prime 5667379591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 2), (349, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p349 (.cons p1873 .nil)))))) (by decide +kernel)
private theorem row18819 : Covered 18819 18820 :=
  one (certified_pair (j:=18819) (d:=69) p5667379453 p5667379591 (by decide +kernel))
private theorem p18773 : Nat.Prime 18773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 2)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p150961 : Nat.Prime 150961 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p5667981707 : Nat.Prime 5667981707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (18773, 1), (150961, 1)]) (.cons p2 (.cons p18773 (.cons p150961 .nil))) (by decide +kernel)
private theorem p805111 : Nat.Prime 805111 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p571 .nil))))) (by decide +kernel)
private theorem p12881777 : Nat.Prime 12881777 :=
  certified_prime (a:=3) (f:=[(2, 4), (805111, 1)]) (.cons p2 (.cons p805111 .nil)) (by decide +kernel)
private theorem p5667981881 : Nat.Prime 5667981881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (12881777, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p12881777 .nil)))) (by decide +kernel)
private theorem row18820 : Covered 18820 18821 :=
  one (certified_pair (j:=18820) (d:=87) p5667981707 p5667981881 (by decide +kernel))
private theorem p5668583369 : Nat.Prime 5668583369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (31, 1), (109, 1), (1033, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p31 (.cons p109 (.cons p1033 .nil)))))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p101224729 : Nat.Prime 101224729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (11, 2), (1291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p2834292413 : Nat.Prime 2834292413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (101224729, 1)]) (.cons p2 (.cons p7 (.cons p101224729 .nil))) (by decide +kernel)
private theorem p5668584827 : Nat.Prime 5668584827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2834292413, 1)]) (.cons p2 (.cons p2834292413 .nil)) (by decide +kernel)
private theorem row18821 : Covered 18821 18822 :=
  one (certified_pair (j:=18821) (d:=729) p5668583369 p5668584827 (by decide +kernel))
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p11311 : Nat.Prime 11311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5669186311 : Nat.Prime 5669186311 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (5569, 1), (11311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5569 (.cons p11311 .nil))))) (by decide +kernel)
private theorem p1867321 : Nat.Prime 1867321 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p5669186557 : Nat.Prime 5669186557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (1867321, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p1867321 .nil))))) (by decide +kernel)
private theorem row18822 : Covered 18822 18823 :=
  one (certified_pair (j:=18822) (d:=123) p5669186311 p5669186557 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p107741 : Nat.Prime 107741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (5387, 1)]) (.cons p2 (.cons p5 (.cons p5387 .nil))) (by decide +kernel)
private theorem p215483 : Nat.Prime 215483 :=
  certified_prime (a:=2) (f:=[(2, 1), (107741, 1)]) (.cons p2 (.cons p107741 .nil)) (by decide +kernel)
private theorem p5669788697 : Nat.Prime 5669788697 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (23, 1), (215483, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p215483 .nil))))) (by decide +kernel)
private theorem p4788673 : Nat.Prime 4788673 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 2), (509, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p509 .nil)))) (by decide +kernel)
private theorem p76618769 : Nat.Prime 76618769 :=
  certified_prime (a:=3) (f:=[(2, 4), (4788673, 1)]) (.cons p2 (.cons p4788673 .nil)) (by decide +kernel)
private theorem p5669788907 : Nat.Prime 5669788907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (76618769, 1)]) (.cons p2 (.cons p37 (.cons p76618769 .nil))) (by decide +kernel)
private theorem row18823 : Covered 18823 18824 :=
  one (certified_pair (j:=18823) (d:=105) p5669788697 p5669788907 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p40031 : Nat.Prime 40031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (4003, 1)]) (.cons p2 (.cons p5 (.cons p4003 .nil))) (by decide +kernel)
private theorem p5670391151 : Nat.Prime 5670391151 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 2), (2833, 1), (40031, 1)]) (.cons p2 (.cons p5 (.cons p2833 (.cons p40031 .nil)))) (by decide +kernel)
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p32967391 : Nat.Prime 32967391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (11329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p11329 .nil))))) (by decide +kernel)
private theorem p5670391253 : Nat.Prime 5670391253 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (32967391, 1)]) (.cons p2 (.cons p43 (.cons p32967391 .nil))) (by decide +kernel)
private theorem row18824 : Covered 18824 18825 :=
  one (certified_pair (j:=18824) (d:=51) p5670391151 p5670391253 (by decide +kernel))
private theorem p166843 : Nat.Prime 166843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5670993571 : Nat.Prime 5670993571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (103, 1), (166843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p166843 .nil)))))) (by decide +kernel)
private theorem p217981 : Nat.Prime 217981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p173 .nil))))) (by decide +kernel)
private theorem p5670993697 : Nat.Prime 5670993697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (271, 1), (217981, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p217981 .nil)))) (by decide +kernel)
private theorem row18825 : Covered 18825 18826 :=
  one (certified_pair (j:=18825) (d:=63) p5670993571 p5670993697 (by decide +kernel))
private theorem p37649 : Nat.Prime 37649 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p5671595957 : Nat.Prime 5671595957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (2897, 1), (37649, 1)]) (.cons p2 (.cons p13 (.cons p2897 (.cons p37649 .nil)))) (by decide +kernel)
private theorem p5671596239 : Nat.Prime 5671596239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 3), (11, 1), (653, 1), (1151, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p653 (.cons p1151 .nil))))) (by decide +kernel)
private theorem row18826 : Covered 18826 18827 :=
  one (certified_pair (j:=18826) (d:=141) p5671595957 p5671596239 (by decide +kernel))
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p347561 : Nat.Prime 347561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (8689, 1)]) (.cons p2 (.cons p5 (.cons p8689 .nil))) (by decide +kernel)
private theorem p2085367 : Nat.Prime 2085367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (347561, 1)]) (.cons p2 (.cons p3 (.cons p347561 .nil))) (by decide +kernel)
private theorem p283609913 : Nat.Prime 283609913 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (2085367, 1)]) (.cons p2 (.cons p17 (.cons p2085367 .nil))) (by decide +kernel)
private theorem p5672198261 : Nat.Prime 5672198261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (283609913, 1)]) (.cons p2 (.cons p5 (.cons p283609913 .nil))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p19087 : Nat.Prime 19087 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p3181 .nil))) (by decide +kernel)
private theorem p9238109 : Nat.Prime 9238109 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (19087, 1)]) (.cons p2 (.cons p11 (.cons p19087 .nil))) (by decide +kernel)
private theorem p5672198927 : Nat.Prime 5672198927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (307, 1), (9238109, 1)]) (.cons p2 (.cons p307 (.cons p9238109 .nil))) (by decide +kernel)
private theorem row18827 : Covered 18827 18828 :=
  one (certified_pair (j:=18827) (d:=333) p5672198261 p5672198927 (by decide +kernel))
private theorem p201163 : Nat.Prime 201163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2579 .nil)))) (by decide +kernel)
private theorem p2011631 : Nat.Prime 2011631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (201163, 1)]) (.cons p2 (.cons p5 (.cons p201163 .nil))) (by decide +kernel)
private theorem p4023263 : Nat.Prime 4023263 :=
  certified_prime (a:=5) (f:=[(2, 1), (2011631, 1)]) (.cons p2 (.cons p2011631 .nil)) (by decide +kernel)
private theorem p5672800831 : Nat.Prime 5672800831 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (4023263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p4023263 .nil))))) (by decide +kernel)
private theorem p293441 : Nat.Prime 293441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5672801413 : Nat.Prime 5672801413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (179, 1), (293441, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p293441 .nil)))) (by decide +kernel)
private theorem row18828 : Covered 18828 18829 :=
  one (certified_pair (j:=18828) (d:=291) p5672800831 p5672801413 (by decide +kernel))
private theorem p14183509 : Nat.Prime 14183509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (251, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p251 (.cons p277 .nil))))) (by decide +kernel)
private theorem p5673403601 : Nat.Prime 5673403601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (14183509, 1)]) (.cons p2 (.cons p5 (.cons p14183509 .nil))) (by decide +kernel)
private theorem p5673403763 : Nat.Prime 5673403763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (53, 1), (337, 1), (643, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p53 (.cons p337 (.cons p643 .nil)))))) (by decide +kernel)
private theorem row18829 : Covered 18829 18830 :=
  one (certified_pair (j:=18829) (d:=81) p5673403601 p5673403763 (by decide +kernel))
private theorem p62627 : Nat.Prime 62627 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (181, 1)]) (.cons p2 (.cons p173 (.cons p181 .nil))) (by decide +kernel)
private theorem p567400621 : Nat.Prime 567400621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (151, 1), (62627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p62627 .nil))))) (by decide +kernel)
private theorem p5674006211 : Nat.Prime 5674006211 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (567400621, 1)]) (.cons p2 (.cons p5 (.cons p567400621 .nil))) (by decide +kernel)
private theorem p813361 : Nat.Prime 813361 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (3389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3389 .nil)))) (by decide +kernel)
private theorem p5674006337 : Nat.Prime 5674006337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (109, 1), (813361, 1)]) (.cons p2 (.cons p109 (.cons p813361 .nil))) (by decide +kernel)
private theorem row18830 : Covered 18830 18831 :=
  one (certified_pair (j:=18830) (d:=63) p5674006211 p5674006337 (by decide +kernel))
private theorem p773951 : Nat.Prime 773951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (23, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p673 .nil)))) (by decide +kernel)
private theorem p5674608733 : Nat.Prime 5674608733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (47, 1), (773951, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p773951 .nil))))) (by decide +kernel)
private theorem p35028451 : Nat.Prime 35028451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (5, 2), (31, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5674609063 : Nat.Prime 5674609063 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (35028451, 1)]) (.cons p2 (.cons p3 (.cons p35028451 .nil))) (by decide +kernel)
private theorem row18831 : Covered 18831 18832 :=
  one (certified_pair (j:=18831) (d:=165) p5674608733 p5674609063 (by decide +kernel))
private theorem p58417 : Nat.Prime 58417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p1217 .nil))) (by decide +kernel)
private theorem p5675211551 : Nat.Prime 5675211551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (67, 1), (58417, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 (.cons p58417 .nil))))) (by decide +kernel)
private theorem p5675211557 : Nat.Prime 5675211557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (5381, 2)]) (.cons p2 (.cons p7 (.cons p5381 .nil))) (by decide +kernel)
private theorem row18832 : Covered 18832 18833 :=
  one (certified_pair (j:=18832) (d:=3) p5675211551 p5675211557 (by decide +kernel))
private theorem p1545701 : Nat.Prime 1545701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1418953519 : Nat.Prime 1418953519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (1545701, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1545701 .nil)))) (by decide +kernel)
private theorem p5675814077 : Nat.Prime 5675814077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1418953519, 1)]) (.cons p2 (.cons p1418953519 .nil)) (by decide +kernel)
private theorem p149363537 : Nat.Prime 149363537 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (1033, 1), (1291, 1)]) (.cons p2 (.cons p7 (.cons p1033 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p5675814407 : Nat.Prime 5675814407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (149363537, 1)]) (.cons p2 (.cons p19 (.cons p149363537 .nil))) (by decide +kernel)
private theorem row18833 : Covered 18833 18834 :=
  one (certified_pair (j:=18833) (d:=165) p5675814077 p5675814407 (by decide +kernel))
private theorem p5676416791 : Nat.Prime 5676416791 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (23, 1), (29, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p23 (.cons p29 (.cons p37 (.cons p41 .nil))))))))) (by decide +kernel)
private theorem p11437 : Nat.Prime 11437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p1075079 : Nat.Prime 1075079 :=
  certified_prime (a:=11) (f:=[(2, 1), (47, 1), (11437, 1)]) (.cons p2 (.cons p47 (.cons p11437 .nil))) (by decide +kernel)
private theorem p473034761 : Nat.Prime 473034761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (1075079, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1075079 .nil)))) (by decide +kernel)
private theorem p5676417133 : Nat.Prime 5676417133 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (473034761, 1)]) (.cons p2 (.cons p3 (.cons p473034761 .nil))) (by decide +kernel)
private theorem row18834 : Covered 18834 18835 :=
  one (certified_pair (j:=18834) (d:=171) p5676416791 p5676417133 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18367 : Nat.Prime 18367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p3061 .nil))) (by decide +kernel)
private theorem p5677019297 : Nat.Prime 5677019297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (13, 1), (743, 1), (18367, 1)]) (.cons p2 (.cons p13 (.cons p743 (.cons p18367 .nil)))) (by decide +kernel)
private theorem p22651 : Nat.Prime 22651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p5677020131 : Nat.Prime 5677020131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (353, 1), (22651, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p353 (.cons p22651 .nil))))) (by decide +kernel)
private theorem row18835 : Covered 18835 18836 :=
  one (certified_pair (j:=18835) (d:=417) p5677019297 p5677020131 (by decide +kernel))
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p202772191 : Nat.Prime 202772191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (487, 1), (13879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p487 (.cons p13879 .nil))))) (by decide +kernel)
private theorem p5677621349 : Nat.Prime 5677621349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (202772191, 1)]) (.cons p2 (.cons p7 (.cons p202772191 .nil))) (by decide +kernel)
private theorem p161977 : Nat.Prime 161977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p397 .nil)))) (by decide +kernel)
private theorem p971863 : Nat.Prime 971863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (161977, 1)]) (.cons p2 (.cons p3 (.cons p161977 .nil))) (by decide +kernel)
private theorem p5677623647 : Nat.Prime 5677623647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (127, 1), (971863, 1)]) (.cons p2 (.cons p23 (.cons p127 (.cons p971863 .nil)))) (by decide +kernel)
private theorem row18836 : Covered 18836 18837 :=
  one (certified_pair (j:=18836) (d:=1149) p5677621349 p5677623647 (by decide +kernel))
private theorem p204311 : Nat.Prime 204311 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (20431, 1)]) (.cons p2 (.cons p5 (.cons p20431 .nil))) (by decide +kernel)
private theorem p408623 : Nat.Prime 408623 :=
  certified_prime (a:=5) (f:=[(2, 1), (204311, 1)]) (.cons p2 (.cons p204311 .nil)) (by decide +kernel)
private theorem p5678225209 : Nat.Prime 5678225209 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (193, 1), (408623, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p408623 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p24683 : Nat.Prime 24683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5678225419 : Nat.Prime 5678225419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1667, 1), (24683, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1667 (.cons p24683 .nil))))) (by decide +kernel)
private theorem row18837 : Covered 18837 18838 :=
  one (certified_pair (j:=18837) (d:=105) p5678225209 p5678225419 (by decide +kernel))
private theorem p10796251 : Nat.Prime 10796251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (2879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p5678828027 : Nat.Prime 5678828027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (263, 1), (10796251, 1)]) (.cons p2 (.cons p263 (.cons p10796251 .nil))) (by decide +kernel)
private theorem p792247 : Nat.Prime 792247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1451 .nil))))) (by decide +kernel)
private theorem p3168989 : Nat.Prime 3168989 :=
  certified_prime (a:=2) (f:=[(2, 2), (792247, 1)]) (.cons p2 (.cons p792247 .nil)) (by decide +kernel)
private theorem p709853537 : Nat.Prime 709853537 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (3168989, 1)]) (.cons p2 (.cons p7 (.cons p3168989 .nil))) (by decide +kernel)
private theorem p5678828297 : Nat.Prime 5678828297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (709853537, 1)]) (.cons p2 (.cons p709853537 .nil)) (by decide +kernel)
private theorem row18838 : Covered 18838 18839 :=
  one (certified_pair (j:=18838) (d:=135) p5678828027 p5678828297 (by decide +kernel))
private theorem p24247 : Nat.Prime 24247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (449, 1)]) (.cons p2 (.cons p3 (.cons p449 .nil))) (by decide +kernel)
private theorem p1115363 : Nat.Prime 1115363 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (24247, 1)]) (.cons p2 (.cons p23 (.cons p24247 .nil))) (by decide +kernel)
private theorem p2230727 : Nat.Prime 2230727 :=
  certified_prime (a:=5) (f:=[(2, 1), (1115363, 1)]) (.cons p2 (.cons p1115363 .nil)) (by decide +kernel)
private theorem p5679430943 : Nat.Prime 5679430943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (67, 1), (2230727, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p2230727 .nil)))) (by decide +kernel)
private theorem p283971557 : Nat.Prime 283971557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (353, 1), (389, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p353 (.cons p389 .nil))))) (by decide +kernel)
private theorem p5679431141 : Nat.Prime 5679431141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (283971557, 1)]) (.cons p2 (.cons p5 (.cons p283971557 .nil))) (by decide +kernel)
private theorem row18839 : Covered 18839 18840 :=
  one (certified_pair (j:=18839) (d:=99) p5679430943 p5679431141 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8231933 : Nat.Prime 8231933 :=
  certified_prime (a:=2) (f:=[(2, 2), (907, 1), (2269, 1)]) (.cons p2 (.cons p907 (.cons p2269 .nil))) (by decide +kernel)
private theorem p5680033771 : Nat.Prime 5680033771 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (8231933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p8231933 .nil))))) (by decide +kernel)
private theorem p5680034137 : Nat.Prime 5680034137 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (7, 2), (283, 1), (5689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 (.cons p5689 .nil))))) (by decide +kernel)
private theorem row18840 : Covered 18840 18841 :=
  one (certified_pair (j:=18840) (d:=183) p5680033771 p5680034137 (by decide +kernel))
private theorem p355039801 : Nat.Prime 355039801 :=
  certified_prime (a:=33) (f:=[(2, 3), (3, 1), (5, 2), (157, 1), (3769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p3769 .nil))))) (by decide +kernel)
private theorem p5680636817 : Nat.Prime 5680636817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (355039801, 1)]) (.cons p2 (.cons p355039801 .nil)) (by decide +kernel)
private theorem p21019 : Nat.Prime 21019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p13513 : Nat.Prime 13513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p135131 : Nat.Prime 135131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13513, 1)]) (.cons p2 (.cons p5 (.cons p13513 .nil))) (by decide +kernel)
private theorem p5680636979 : Nat.Prime 5680636979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (21019, 1), (135131, 1)]) (.cons p2 (.cons p21019 (.cons p135131 .nil))) (by decide +kernel)
private theorem row18841 : Covered 18841 18842 :=
  one (certified_pair (j:=18841) (d:=81) p5680636817 p5680636979 (by decide +kernel))
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p910747 : Nat.Prime 910747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p5681239787 : Nat.Prime 5681239787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3119, 1), (910747, 1)]) (.cons p2 (.cons p3119 (.cons p910747 .nil))) (by decide +kernel)
private theorem p189881 : Nat.Prime 189881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p101 .nil)))) (by decide +kernel)
private theorem p12911909 : Nat.Prime 12911909 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (189881, 1)]) (.cons p2 (.cons p17 (.cons p189881 .nil))) (by decide +kernel)
private theorem p5681239961 : Nat.Prime 5681239961 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 1), (11, 1), (12911909, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p12911909 .nil)))) (by decide +kernel)
private theorem row18842 : Covered 18842 18843 :=
  one (certified_pair (j:=18842) (d:=87) p5681239787 p5681239961 (by decide +kernel))
private theorem p350731 : Nat.Prime 350731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p37878949 : Nat.Prime 37878949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (350731, 1)]) (.cons p2 (.cons p3 (.cons p350731 .nil))) (by decide +kernel)
private theorem p5681842351 : Nat.Prime 5681842351 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (37878949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37878949 .nil)))) (by decide +kernel)
private theorem p5681843413 : Nat.Prime 5681843413 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (1471, 1), (6569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1471 (.cons p6569 .nil))))) (by decide +kernel)
private theorem row18843 : Covered 18843 18844 :=
  one (certified_pair (j:=18843) (d:=531) p5681842351 p5681843413 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5682445913 : Nat.Prime 5682445913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (1163, 1), (4271, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1163 (.cons p4271 .nil))))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p41651 : Nat.Prime 41651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5682445931 : Nat.Prime 5682445931 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (1949, 1), (41651, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1949 (.cons p41651 .nil))))) (by decide +kernel)
private theorem row18844 : Covered 18844 18845 :=
  one (certified_pair (j:=18844) (d:=9) p5682445913 p5682445931 (by decide +kernel))
private theorem p16714849 : Nat.Prime 16714849 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (157, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p5683048661 : Nat.Prime 5683048661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (16714849, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p16714849 .nil)))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p35129 : Nat.Prime 35129 :=
  certified_prime (a:=3) (f:=[(2, 3), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p281033 : Nat.Prime 281033 :=
  certified_prime (a:=3) (f:=[(2, 3), (35129, 1)]) (.cons p2 (.cons p35129 .nil)) (by decide +kernel)
private theorem p5683049327 : Nat.Prime 5683049327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (10111, 1), (281033, 1)]) (.cons p2 (.cons p10111 (.cons p281033 .nil))) (by decide +kernel)
private theorem row18845 : Covered 18845 18846 :=
  one (certified_pair (j:=18845) (d:=333) p5683048661 p5683049327 (by decide +kernel))
private theorem p5683651957 : Nat.Prime 5683651957 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (17, 1), (59, 1), (71, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p71 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p86115943 : Nat.Prime 86115943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 2), (19, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p2081 .nil))))) (by decide +kernel)
private theorem p5683652239 : Nat.Prime 5683652239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (86115943, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p86115943 .nil)))) (by decide +kernel)
private theorem row18846 : Covered 18846 18847 :=
  one (certified_pair (j:=18846) (d:=141) p5683651957 p5683652239 (by decide +kernel))
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p5684255039 : Nat.Prime 5684255039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (5113, 1), (7219, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5113 (.cons p7219 .nil))))) (by decide +kernel)
private theorem p55441 : Nat.Prime 55441 :=
  certified_prime (a:=38) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p9868499 : Nat.Prime 9868499 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (55441, 1)]) (.cons p2 (.cons p89 (.cons p55441 .nil))) (by decide +kernel)
private theorem p1421063857 : Nat.Prime 1421063857 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (9868499, 1)]) (.cons p2 (.cons p3 (.cons p9868499 .nil))) (by decide +kernel)
private theorem p5684255429 : Nat.Prime 5684255429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1421063857, 1)]) (.cons p2 (.cons p1421063857 .nil)) (by decide +kernel)
private theorem row18847 : Covered 18847 18848 :=
  one (certified_pair (j:=18847) (d:=195) p5684255039 p5684255429 (by decide +kernel))
private theorem p246247 : Nat.Prime 246247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p5684858243 : Nat.Prime 5684858243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (97, 1), (246247, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 (.cons p246247 .nil))))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5684858561 : Nat.Prime 5684858561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (2711, 1), (6553, 1)]) (.cons p2 (.cons p5 (.cons p2711 (.cons p6553 .nil)))) (by decide +kernel)
private theorem row18848 : Covered 18848 18849 :=
  one (certified_pair (j:=18848) (d:=159) p5684858243 p5684858561 (by decide +kernel))
private theorem p12306193 : Nat.Prime 12306193 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (449, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p571 .nil)))) (by decide +kernel)
private theorem p5685461167 : Nat.Prime 5685461167 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (12306193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p12306193 .nil))))) (by decide +kernel)
private theorem p230891 : Nat.Prime 230891 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p2770693 : Nat.Prime 2770693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (230891, 1)]) (.cons p2 (.cons p3 (.cons p230891 .nil))) (by decide +kernel)
private theorem p5685462037 : Nat.Prime 5685462037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (19, 1), (2770693, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2770693 .nil)))) (by decide +kernel)
private theorem row18849 : Covered 18849 18850 :=
  one (certified_pair (j:=18849) (d:=435) p5685461167 p5685462037 (by decide +kernel))
private theorem p11833 : Nat.Prime 11833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p240263 : Nat.Prime 240263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (67, 1), (163, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p163 .nil)))) (by decide +kernel)
private theorem p5686064159 : Nat.Prime 5686064159 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (11833, 1), (240263, 1)]) (.cons p2 (.cons p11833 (.cons p240263 .nil))) (by decide +kernel)
private theorem p7642561 : Nat.Prime 7642561 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (5, 1), (19, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p419 .nil))))) (by decide +kernel)
private theorem p45855367 : Nat.Prime 45855367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7642561, 1)]) (.cons p2 (.cons p3 (.cons p7642561 .nil))) (by decide +kernel)
private theorem p5686065509 : Nat.Prime 5686065509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (45855367, 1)]) (.cons p2 (.cons p31 (.cons p45855367 .nil))) (by decide +kernel)
private theorem row18850 : Covered 18850 18851 :=
  one (certified_pair (j:=18850) (d:=675) p5686064159 p5686065509 (by decide +kernel))
private theorem p9697 : Nat.Prime 9697 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p155153 : Nat.Prime 155153 :=
  certified_prime (a:=3) (f:=[(2, 4), (9697, 1)]) (.cons p2 (.cons p9697 .nil)) (by decide +kernel)
private theorem p2843333879 : Nat.Prime 2843333879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (11, 1), (17, 1), (155153, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p155153 .nil))))) (by decide +kernel)
private theorem p5686667759 : Nat.Prime 5686667759 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2843333879, 1)]) (.cons p2 (.cons p2843333879 .nil)) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p83627477 : Nat.Prime 83627477 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (163, 1), (2729, 1)]) (.cons p2 (.cons p47 (.cons p163 (.cons p2729 .nil)))) (by decide +kernel)
private theorem p5686668437 : Nat.Prime 5686668437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (83627477, 1)]) (.cons p2 (.cons p17 (.cons p83627477 .nil))) (by decide +kernel)
private theorem row18851 : Covered 18851 18852 :=
  one (certified_pair (j:=18851) (d:=339) p5686667759 p5686668437 (by decide +kernel))
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p88339 : Nat.Prime 88339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14723, 1)]) (.cons p2 (.cons p3 (.cons p14723 .nil))) (by decide +kernel)
private theorem p883391 : Nat.Prime 883391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (88339, 1)]) (.cons p2 (.cons p5 (.cons p88339 .nil))) (by decide +kernel)
private theorem p5687271259 : Nat.Prime 5687271259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (37, 1), (883391, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p883391 .nil))))) (by decide +kernel)
private theorem p1393939 : Nat.Prime 1393939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p13939391 : Nat.Prime 13939391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1393939, 1)]) (.cons p2 (.cons p5 (.cons p1393939 .nil))) (by decide +kernel)
private theorem p5687271529 : Nat.Prime 5687271529 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 1), (17, 1), (13939391, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p13939391 .nil)))) (by decide +kernel)
private theorem row18852 : Covered 18852 18853 :=
  one (certified_pair (j:=18852) (d:=135) p5687271259 p5687271529 (by decide +kernel))
private theorem p833999 : Nat.Prime 833999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (167, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p167 (.cons p227 .nil)))) (by decide +kernel)
private theorem p51707939 : Nat.Prime 51707939 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (833999, 1)]) (.cons p2 (.cons p31 (.cons p833999 .nil))) (by decide +kernel)
private theorem p5687873291 : Nat.Prime 5687873291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (51707939, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p51707939 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p101569217 : Nat.Prime 101569217 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (191, 1), (1187, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p5687876153 : Nat.Prime 5687876153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (101569217, 1)]) (.cons p2 (.cons p7 (.cons p101569217 .nil))) (by decide +kernel)
private theorem row18853 : Covered 18853 18854 :=
  one (certified_pair (j:=18853) (d:=1431) p5687873291 p5687876153 (by decide +kernel))
private theorem p23531 : Nat.Prime 23531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p181 .nil)))) (by decide +kernel)
private theorem p711059759 : Nat.Prime 711059759 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (521, 1), (23531, 1)]) (.cons p2 (.cons p29 (.cons p521 (.cons p23531 .nil)))) (by decide +kernel)
private theorem p5688478073 : Nat.Prime 5688478073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (711059759, 1)]) (.cons p2 (.cons p711059759 .nil)) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p48073 : Nat.Prime 48073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p2003 .nil))) (by decide +kernel)
private theorem p5688478091 : Nat.Prime 5688478091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11833, 1), (48073, 1)]) (.cons p2 (.cons p5 (.cons p11833 (.cons p48073 .nil)))) (by decide +kernel)
private theorem row18854 : Covered 18854 18855 :=
  one (certified_pair (j:=18854) (d:=9) p5688478073 p5688478091 (by decide +kernel))
private theorem p14939 : Nat.Prime 14939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p29879 : Nat.Prime 29879 :=
  certified_prime (a:=11) (f:=[(2, 1), (14939, 1)]) (.cons p2 (.cons p14939 .nil)) (by decide +kernel)
private theorem p5689081117 : Nat.Prime 5689081117 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (41, 1), (43, 1), (29879, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 (.cons p29879 .nil))))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p5689081831 : Nat.Prime 5689081831 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (157, 1), (379, 1), (3187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p379 (.cons p3187 .nil)))))) (by decide +kernel)
private theorem row18855 : Covered 18855 18856 :=
  one (certified_pair (j:=18855) (d:=357) p5689081117 p5689081831 (by decide +kernel))
private theorem p31147 : Nat.Prime 31147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem p406406057 : Nat.Prime 406406057 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (233, 1), (31147, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p31147 .nil)))) (by decide +kernel)
private theorem p5689684799 : Nat.Prime 5689684799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (406406057, 1)]) (.cons p2 (.cons p7 (.cons p406406057 .nil))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p1157381 : Nat.Prime 1157381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (1181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p5689684997 : Nat.Prime 5689684997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1229, 1), (1157381, 1)]) (.cons p2 (.cons p1229 (.cons p1157381 .nil))) (by decide +kernel)
private theorem row18856 : Covered 18856 18857 :=
  one (certified_pair (j:=18856) (d:=99) p5689684799 p5689684997 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p5690287781 : Nat.Prime 5690287781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (1301, 1), (7541, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1301 (.cons p7541 .nil))))) (by decide +kernel)
private theorem p16111 : Nat.Prime 16111 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p451109 : Nat.Prime 451109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (16111, 1)]) (.cons p2 (.cons p7 (.cons p16111 .nil))) (by decide +kernel)
private theorem p5690288927 : Nat.Prime 5690288927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (53, 1), (451109, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 (.cons p451109 .nil))))) (by decide +kernel)
private theorem row18857 : Covered 18857 18858 :=
  one (certified_pair (j:=18857) (d:=573) p5690287781 p5690288927 (by decide +kernel))
private theorem p16619 : Nat.Prime 16619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1187, 1)]) (.cons p2 (.cons p7 (.cons p1187 .nil))) (by decide +kernel)
private theorem p398857 : Nat.Prime 398857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (16619, 1)]) (.cons p2 (.cons p3 (.cons p16619 .nil))) (by decide +kernel)
private theorem p5690891677 : Nat.Prime 5690891677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (41, 1), (398857, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p398857 .nil))))) (by decide +kernel)
private theorem p35128963 : Nat.Prime 35128963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 2), (127, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5690892007 : Nat.Prime 5690892007 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (35128963, 1)]) (.cons p2 (.cons p3 (.cons p35128963 .nil))) (by decide +kernel)
private theorem row18858 : Covered 18858 18859 :=
  one (certified_pair (j:=18858) (d:=165) p5690891677 p5690892007 (by decide +kernel))
private theorem p1884601 : Nat.Prime 1884601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 .nil)))) (by decide +kernel)
private theorem p2845747511 : Nat.Prime 2845747511 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (151, 1), (1884601, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p1884601 .nil)))) (by decide +kernel)
private theorem p5691495023 : Nat.Prime 5691495023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2845747511, 1)]) (.cons p2 (.cons p2845747511 .nil)) (by decide +kernel)
private theorem p17659 : Nat.Prime 17659 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p5691495701 : Nat.Prime 5691495701 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (293, 1), (17659, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p293 (.cons p17659 .nil))))) (by decide +kernel)
private theorem row18859 : Covered 18859 18860 :=
  one (certified_pair (j:=18859) (d:=339) p5691495023 p5691495701 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p18869 : Nat.Prime 18869 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (89, 1)]) (.cons p2 (.cons p53 (.cons p89 .nil))) (by decide +kernel)
private theorem p5692098017 : Nat.Prime 5692098017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (11, 1), (857, 1), (18869, 1)]) (.cons p2 (.cons p11 (.cons p857 (.cons p18869 .nil)))) (by decide +kernel)
private theorem p46691 : Nat.Prime 46691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5692099811 : Nat.Prime 5692099811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (167, 1), (46691, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p167 (.cons p46691 .nil))))) (by decide +kernel)
private theorem row18860 : Covered 18860 18861 :=
  one (certified_pair (j:=18860) (d:=897) p5692098017 p5692099811 (by decide +kernel))
private theorem p317957 : Nat.Prime 317957 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2741, 1)]) (.cons p2 (.cons p29 (.cons p2741 .nil))) (by decide +kernel)
private theorem p5692702129 : Nat.Prime 5692702129 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 4), (3, 1), (373, 1), (317957, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p317957 .nil)))) (by decide +kernel)
private theorem p948783811 : Nat.Prime 948783811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p23 (.cons p293 .nil))))))) (by decide +kernel)
private theorem p5692702867 : Nat.Prime 5692702867 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (948783811, 1)]) (.cons p2 (.cons p3 (.cons p948783811 .nil))) (by decide +kernel)
private theorem row18861 : Covered 18861 18862 :=
  one (certified_pair (j:=18861) (d:=369) p5692702129 p5692702867 (by decide +kernel))
private theorem p44777 : Nat.Prime 44777 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (193, 1)]) (.cons p2 (.cons p29 (.cons p193 .nil))) (by decide +kernel)
private theorem p5693305997 : Nat.Prime 5693305997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (239, 1), (44777, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p239 (.cons p44777 .nil))))) (by decide +kernel)
private theorem p31121 : Nat.Prime 31121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p389 .nil))) (by decide +kernel)
private theorem p186727 : Nat.Prime 186727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31121, 1)]) (.cons p2 (.cons p3 (.cons p31121 .nil))) (by decide +kernel)
private theorem p5693306231 : Nat.Prime 5693306231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (3049, 1), (186727, 1)]) (.cons p2 (.cons p5 (.cons p3049 (.cons p186727 .nil)))) (by decide +kernel)
private theorem row18862 : Covered 18862 18863 :=
  one (certified_pair (j:=18862) (d:=117) p5693305997 p5693306231 (by decide +kernel))
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p5693909747 : Nat.Prime 5693909747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (89, 1), (929, 1), (4919, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p929 (.cons p4919 .nil))))) (by decide +kernel)
private theorem p6907 : Nat.Prime 6907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p5693909777 : Nat.Prime 5693909777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (67, 1), (769, 1), (6907, 1)]) (.cons p2 (.cons p67 (.cons p769 (.cons p6907 .nil)))) (by decide +kernel)
private theorem row18863 : Covered 18863 18864 :=
  one (certified_pair (j:=18863) (d:=15) p5693909747 p5693909777 (by decide +kernel))
private theorem p8787829 : Nat.Prime 8787829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (233, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 (.cons p449 .nil))))) (by decide +kernel)
private theorem p5694513193 : Nat.Prime 5694513193 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 4), (8787829, 1)]) (.cons p2 (.cons p3 (.cons p8787829 .nil))) (by decide +kernel)
private theorem p6123133 : Nat.Prime 6123133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (79, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2153 .nil)))) (by decide +kernel)
private theorem p5694513691 : Nat.Prime 5694513691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (6123133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p6123133 .nil))))) (by decide +kernel)
private theorem row18864 : Covered 18864 18865 :=
  one (certified_pair (j:=18864) (d:=249) p5694513193 p5694513691 (by decide +kernel))
private theorem p654611 : Nat.Prime 654611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (541, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p541 .nil)))) (by decide +kernel)
private theorem p3927667 : Nat.Prime 3927667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (654611, 1)]) (.cons p2 (.cons p3 (.cons p654611 .nil))) (by decide +kernel)
private theorem p5695117151 : Nat.Prime 5695117151 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (29, 1), (3927667, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p3927667 .nil)))) (by decide +kernel)
private theorem p5695117157 : Nat.Prime 5695117157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 2), (389, 2)]) (.cons p2 (.cons p97 (.cons p389 .nil))) (by decide +kernel)
private theorem row18865 : Covered 18865 18866 :=
  one (certified_pair (j:=18865) (d:=3) p5695117151 p5695117157 (by decide +kernel))
private theorem p10133 : Nat.Prime 10133 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p149 .nil))) (by decide +kernel)
private theorem p3485753 : Nat.Prime 3485753 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (10133, 1)]) (.cons p2 (.cons p43 (.cons p10133 .nil))) (by decide +kernel)
private theorem p5695720403 : Nat.Prime 5695720403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (43, 1), (3485753, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p3485753 .nil)))) (by decide +kernel)
private theorem p33997 : Nat.Prime 33997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p2833 .nil))) (by decide +kernel)
private theorem p5695721393 : Nat.Prime 5695721393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (37, 1), (283, 1), (33997, 1)]) (.cons p2 (.cons p37 (.cons p283 (.cons p33997 .nil)))) (by decide +kernel)
private theorem row18866 : Covered 18866 18867 :=
  one (certified_pair (j:=18866) (d:=495) p5695720403 p5695721393 (by decide +kernel))
private theorem p38711 : Nat.Prime 38711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5696323651 : Nat.Prime 5696323651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (109, 1), (38711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p38711 .nil))))) (by decide +kernel)
private theorem p23251 : Nat.Prime 23251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p511523 : Nat.Prime 511523 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23251, 1)]) (.cons p2 (.cons p11 (.cons p23251 .nil))) (by decide +kernel)
private theorem p1023047 : Nat.Prime 1023047 :=
  certified_prime (a:=5) (f:=[(2, 1), (511523, 1)]) (.cons p2 (.cons p511523 .nil)) (by decide +kernel)
private theorem p5696325697 : Nat.Prime 5696325697 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 1), (29, 1), (1023047, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1023047 .nil)))) (by decide +kernel)
private theorem row18867 : Covered 18867 18868 :=
  one (certified_pair (j:=18867) (d:=1023) p5696323651 p5696325697 (by decide +kernel))
private theorem p11083 : Nat.Prime 11083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p5696927993 : Nat.Prime 5696927993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (67, 1), (137, 1), (11083, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p137 (.cons p11083 .nil))))) (by decide +kernel)
private theorem p5530999 : Nat.Prime 5530999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (181, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p181 (.cons p463 .nil))))) (by decide +kernel)
private theorem p5696928971 : Nat.Prime 5696928971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (5530999, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p5530999 .nil)))) (by decide +kernel)
private theorem row18868 : Covered 18868 18869 :=
  one (certified_pair (j:=18868) (d:=489) p5696927993 p5696928971 (by decide +kernel))
private theorem p231607 : Nat.Prime 231607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (4289, 1)]) (.cons p2 (.cons p3 (.cons p4289 .nil))) (by decide +kernel)
private theorem p56975323 : Nat.Prime 56975323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (231607, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p231607 .nil)))) (by decide +kernel)
private theorem p5697532301 : Nat.Prime 5697532301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (56975323, 1)]) (.cons p2 (.cons p5 (.cons p56975323 .nil))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p699427 : Nat.Prime 699427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p61 .nil))))) (by decide +kernel)
private theorem p5697532343 : Nat.Prime 5697532343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4073, 1), (699427, 1)]) (.cons p2 (.cons p4073 (.cons p699427 .nil))) (by decide +kernel)
private theorem row18869 : Covered 18869 18870 :=
  one (certified_pair (j:=18869) (d:=21) p5697532301 p5697532343 (by decide +kernel))
private theorem p452233 : Nat.Prime 452233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p571 .nil)))) (by decide +kernel)
private theorem p189937861 : Nat.Prime 189937861 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (452233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p452233 .nil))))) (by decide +kernel)
private theorem p5698135831 : Nat.Prime 5698135831 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (189937861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p189937861 .nil)))) (by decide +kernel)
private theorem p25321 : Nat.Prime 25321 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p5698136557 : Nat.Prime 5698136557 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (19, 1), (47, 1), (25321, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p47 (.cons p25321 .nil)))))) (by decide +kernel)
private theorem row18870 : Covered 18870 18871 :=
  one (certified_pair (j:=18870) (d:=363) p5698135831 p5698136557 (by decide +kernel))
private theorem p37313 : Nat.Prime 37313 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p83804999 : Nat.Prime 83804999 :=
  certified_prime (a:=11) (f:=[(2, 1), (1123, 1), (37313, 1)]) (.cons p2 (.cons p1123 (.cons p37313 .nil))) (by decide +kernel)
private theorem p5698739933 : Nat.Prime 5698739933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (83804999, 1)]) (.cons p2 (.cons p17 (.cons p83804999 .nil))) (by decide +kernel)
private theorem p2541811 : Nat.Prime 2541811 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (193, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p439 .nil))))) (by decide +kernel)
private theorem p5698740263 : Nat.Prime 5698740263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (59, 1), (2541811, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p2541811 .nil)))) (by decide +kernel)
private theorem row18871 : Covered 18871 18872 :=
  one (certified_pair (j:=18871) (d:=165) p5698739933 p5698740263 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p157571 : Nat.Prime 157571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p5699343071 : Nat.Prime 5699343071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (3617, 1), (157571, 1)]) (.cons p2 (.cons p5 (.cons p3617 (.cons p157571 .nil)))) (by decide +kernel)
private theorem p135841 : Nat.Prime 135841 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p5699344997 : Nat.Prime 5699344997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (617, 1), (135841, 1)]) (.cons p2 (.cons p17 (.cons p617 (.cons p135841 .nil)))) (by decide +kernel)
private theorem row18872 : Covered 18872 18873 :=
  one (certified_pair (j:=18872) (d:=963) p5699343071 p5699344997 (by decide +kernel))
private theorem p211297 : Nat.Prime 211297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5699947873 : Nat.Prime 5699947873 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (281, 1), (211297, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p211297 .nil)))) (by decide +kernel)
private theorem p5699948131 : Nat.Prime 5699948131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (19, 2), (101, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p101 (.cons p193 .nil)))))) (by decide +kernel)
private theorem row18873 : Covered 18873 18874 :=
  one (certified_pair (j:=18873) (d:=129) p5699947873 p5699948131 (by decide +kernel))
private theorem p53633 : Nat.Prime 53633 :=
  certified_prime (a:=3) (f:=[(2, 7), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p750863 : Nat.Prime 750863 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53633, 1)]) (.cons p2 (.cons p7 (.cons p53633 .nil))) (by decide +kernel)
private theorem p5700551897 : Nat.Prime 5700551897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (750863, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p750863 .nil)))) (by decide +kernel)
private theorem p23021 : Nat.Prime 23021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p1151 .nil))) (by decide +kernel)
private theorem p2850276053 : Nat.Prime 2850276053 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2381, 1), (23021, 1)]) (.cons p2 (.cons p13 (.cons p2381 (.cons p23021 .nil)))) (by decide +kernel)
private theorem p5700552107 : Nat.Prime 5700552107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2850276053, 1)]) (.cons p2 (.cons p2850276053 .nil)) (by decide +kernel)
private theorem row18874 : Covered 18874 18875 :=
  one (certified_pair (j:=18874) (d:=105) p5700551897 p5700552107 (by decide +kernel))
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p108863 : Nat.Prime 108863 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (53, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5701155311 : Nat.Prime 5701155311 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (5237, 1), (108863, 1)]) (.cons p2 (.cons p5 (.cons p5237 (.cons p108863 .nil)))) (by decide +kernel)
private theorem p3139403 : Nat.Prime 3139403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (4231, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p4231 .nil)))) (by decide +kernel)
private theorem p6278807 : Nat.Prime 6278807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3139403, 1)]) (.cons p2 (.cons p3139403 .nil)) (by decide +kernel)
private theorem p5701156757 : Nat.Prime 5701156757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (227, 1), (6278807, 1)]) (.cons p2 (.cons p227 (.cons p6278807 .nil))) (by decide +kernel)
private theorem row18875 : Covered 18875 18876 :=
  one (certified_pair (j:=18875) (d:=723) p5701155311 p5701156757 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p6420901 : Nat.Prime 6420901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (17, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1259 .nil))))) (by decide +kernel)
private theorem p5701760089 : Nat.Prime 5701760089 :=
  certified_prime_with_fuel (fuel:=33) (a:=34) (f:=[(2, 3), (3, 1), (37, 1), (6420901, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p6420901 .nil)))) (by decide +kernel)
private theorem p135756193 : Nat.Prime 135756193 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 2), (13, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p29 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p5701760107 : Nat.Prime 5701760107 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (135756193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p135756193 .nil)))) (by decide +kernel)
private theorem row18876 : Covered 18876 18877 :=
  one (certified_pair (j:=18876) (d:=9) p5701760089 p5701760107 (by decide +kernel))
private theorem p1898257 : Nat.Prime 1898257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (71, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p557 .nil)))) (by decide +kernel)
private theorem p5702364029 : Nat.Prime 5702364029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (751, 1), (1898257, 1)]) (.cons p2 (.cons p751 (.cons p1898257 .nil))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p788927 : Nat.Prime 788927 :=
  certified_prime (a:=5) (f:=[(2, 1), (433, 1), (911, 1)]) (.cons p2 (.cons p433 (.cons p911 .nil))) (by decide +kernel)
private theorem p2851182179 : Nat.Prime 2851182179 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (139, 1), (788927, 1)]) (.cons p2 (.cons p13 (.cons p139 (.cons p788927 .nil)))) (by decide +kernel)
private theorem p5702364359 : Nat.Prime 5702364359 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (2851182179, 1)]) (.cons p2 (.cons p2851182179 .nil)) (by decide +kernel)
private theorem row18877 : Covered 18877 18878 :=
  one (certified_pair (j:=18877) (d:=165) p5702364029 p5702364359 (by decide +kernel))
private theorem p515639 : Nat.Prime 515639 :=
  certified_prime (a:=11) (f:=[(2, 1), (311, 1), (829, 1)]) (.cons p2 (.cons p311 (.cons p829 .nil))) (by decide +kernel)
private theorem p5702967341 : Nat.Prime 5702967341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (79, 1), (515639, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p515639 .nil))))) (by decide +kernel)
private theorem p27684317 : Nat.Prime 27684317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (47, 1), (1217, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p1217 .nil)))) (by decide +kernel)
private theorem p5702969303 : Nat.Prime 5702969303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (103, 1), (27684317, 1)]) (.cons p2 (.cons p103 (.cons p27684317 .nil))) (by decide +kernel)
private theorem row18878 : Covered 18878 18879 :=
  one (certified_pair (j:=18878) (d:=981) p5702967341 p5702969303 (by decide +kernel))
private theorem p58657 : Nat.Prime 58657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5703572053 : Nat.Prime 5703572053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (73, 1), (58657, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 (.cons p58657 .nil))))) (by decide +kernel)
private theorem p13921 : Nat.Prime 13921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5703572911 : Nat.Prime 5703572911 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1951, 1), (13921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1951 (.cons p13921 .nil)))))) (by decide +kernel)
private theorem row18879 : Covered 18879 18880 :=
  one (certified_pair (j:=18879) (d:=429) p5703572053 p5703572911 (by decide +kernel))
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p104683 : Nat.Prime 104683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p239 .nil)))) (by decide +kernel)
private theorem p5704176671 : Nat.Prime 5704176671 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (5449, 1), (104683, 1)]) (.cons p2 (.cons p5 (.cons p5449 (.cons p104683 .nil)))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5704176677 : Nat.Prime 5704176677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (3433, 2)]) (.cons p2 (.cons p11 (.cons p3433 .nil))) (by decide +kernel)
private theorem row18880 : Covered 18880 18881 :=
  one (certified_pair (j:=18880) (d:=3) p5704176671 p5704176677 (by decide +kernel))
private theorem p974177 : Nat.Prime 974177 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (4349, 1)]) (.cons p2 (.cons p7 (.cons p4349 .nil))) (by decide +kernel)
private theorem p1426195129 : Nat.Prime 1426195129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (61, 1), (974177, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p974177 .nil)))) (by decide +kernel)
private theorem p5704780517 : Nat.Prime 5704780517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1426195129, 1)]) (.cons p2 (.cons p1426195129 .nil)) (by decide +kernel)
private theorem p63809 : Nat.Prime 63809 :=
  certified_prime (a:=3) (f:=[(2, 6), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p3956159 : Nat.Prime 3956159 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (63809, 1)]) (.cons p2 (.cons p31 (.cons p63809 .nil))) (by decide +kernel)
private theorem p5704781279 : Nat.Prime 5704781279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (103, 1), (3956159, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p3956159 .nil)))) (by decide +kernel)
private theorem row18881 : Covered 18881 18882 :=
  one (certified_pair (j:=18881) (d:=381) p5704780517 p5704781279 (by decide +kernel))
private theorem p5705385121 : Nat.Prime 5705385121 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 3), (5, 1), (1049, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1049 (.cons p1259 .nil))))) (by decide +kernel)
private theorem p49681 : Nat.Prime 49681 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p298087 : Nat.Prime 298087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (49681, 1)]) (.cons p2 (.cons p3 (.cons p49681 .nil))) (by decide +kernel)
private theorem p950897531 : Nat.Prime 950897531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (29, 1), (298087, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p298087 .nil))))) (by decide +kernel)
private theorem p5705385187 : Nat.Prime 5705385187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (950897531, 1)]) (.cons p2 (.cons p3 (.cons p950897531 .nil))) (by decide +kernel)
private theorem row18882 : Covered 18882 18883 :=
  one (certified_pair (j:=18882) (d:=33) p5705385121 p5705385187 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p3227369 : Nat.Prime 3227369 :=
  certified_prime (a:=3) (f:=[(2, 3), (569, 1), (709, 1)]) (.cons p2 (.cons p569 (.cons p709 .nil))) (by decide +kernel)
private theorem p6454739 : Nat.Prime 6454739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3227369, 1)]) (.cons p2 (.cons p3227369 .nil)) (by decide +kernel)
private theorem p5705989277 : Nat.Prime 5705989277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (6454739, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p6454739 .nil)))) (by decide +kernel)
private theorem p393191 : Nat.Prime 393191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p137 .nil))))) (by decide +kernel)
private theorem p3145529 : Nat.Prime 3145529 :=
  certified_prime (a:=3) (f:=[(2, 3), (393191, 1)]) (.cons p2 (.cons p393191 .nil)) (by decide +kernel)
private theorem p5705989607 : Nat.Prime 5705989607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (907, 1), (3145529, 1)]) (.cons p2 (.cons p907 (.cons p3145529 .nil))) (by decide +kernel)
private theorem row18883 : Covered 18883 18884 :=
  one (certified_pair (j:=18883) (d:=165) p5705989277 p5705989607 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5706593681 : Nat.Prime 5706593681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (67, 1), (1013, 1), (1051, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1013 (.cons p1051 .nil))))) (by decide +kernel)
private theorem p2659177 : Nat.Prime 2659177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p947 .nil)))) (by decide +kernel)
private theorem p5706593843 : Nat.Prime 5706593843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (37, 1), (2659177, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p2659177 .nil)))) (by decide +kernel)
private theorem row18884 : Covered 18884 18885 :=
  one (certified_pair (j:=18884) (d:=81) p5706593681 p5706593843 (by decide +kernel))
private theorem p795983 : Nat.Prime 795983 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (97, 1), (373, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p373 .nil)))) (by decide +kernel)
private theorem p5707198111 : Nat.Prime 5707198111 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (239, 1), (795983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p795983 .nil))))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p5707198117 : Nat.Prime 5707198117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 6), (1399, 2)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem row18885 : Covered 18885 18886 :=
  one (certified_pair (j:=18885) (d:=3) p5707198111 p5707198117 (by decide +kernel))
private theorem p39251 : Nat.Prime 39251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p5707801919 : Nat.Prime 5707801919 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (47, 1), (39251, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p47 (.cons p39251 .nil)))))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p3213853 : Nat.Prime 3213853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (107, 1), (2503, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p38566237 : Nat.Prime 38566237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3213853, 1)]) (.cons p2 (.cons p3 (.cons p3213853 .nil))) (by decide +kernel)
private theorem p5707803077 : Nat.Prime 5707803077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (38566237, 1)]) (.cons p2 (.cons p37 (.cons p38566237 .nil))) (by decide +kernel)
private theorem row18886 : Covered 18886 18887 :=
  one (certified_pair (j:=18886) (d:=579) p5707801919 p5707803077 (by decide +kernel))
private theorem p2854203353 : Nat.Prime 2854203353 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (11, 1), (13, 1), (59, 1), (863, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p59 (.cons p863 .nil)))))) (by decide +kernel)
private theorem p5708406707 : Nat.Prime 5708406707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2854203353, 1)]) (.cons p2 (.cons p2854203353 .nil)) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p5708407121 : Nat.Prime 5708407121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (19, 1), (307, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p307 (.cons p941 .nil)))))) (by decide +kernel)
private theorem row18887 : Covered 18887 18888 :=
  one (certified_pair (j:=18887) (d:=207) p5708406707 p5708407121 (by decide +kernel))
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p5709011023 : Nat.Prime 5709011023 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (383, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p383 (.cons p5791 .nil)))))) (by decide +kernel)
private theorem p5709011701 : Nat.Prime 5709011701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (19, 1), (23, 1), (6221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p23 (.cons p6221 .nil))))))) (by decide +kernel)
private theorem row18888 : Covered 18888 18889 :=
  one (certified_pair (j:=18888) (d:=339) p5709011023 p5709011701 (by decide +kernel))
private theorem p5709615833 : Nat.Prime 5709615833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (241, 1), (769, 1), (3851, 1)]) (.cons p2 (.cons p241 (.cons p769 (.cons p3851 .nil)))) (by decide +kernel)
private theorem p19163 : Nat.Prime 19163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5709615851 : Nat.Prime 5709615851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (59, 1), (101, 1), (19163, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p101 (.cons p19163 .nil))))) (by decide +kernel)
private theorem row18889 : Covered 18889 18890 :=
  one (certified_pair (j:=18889) (d:=9) p5709615833 p5709615851 (by decide +kernel))
private theorem p3712757 : Nat.Prime 3712757 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (83, 1), (211, 1)]) (.cons p2 (.cons p53 (.cons p83 (.cons p211 .nil)))) (by decide +kernel)
private theorem p5710220267 : Nat.Prime 5710220267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (769, 1), (3712757, 1)]) (.cons p2 (.cons p769 (.cons p3712757 .nil))) (by decide +kernel)
private theorem p118273 : Nat.Prime 118273 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5710220441 : Nat.Prime 5710220441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (71, 1), (118273, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p71 (.cons p118273 .nil))))) (by decide +kernel)
private theorem row18890 : Covered 18890 18891 :=
  one (certified_pair (j:=18890) (d:=87) p5710220267 p5710220441 (by decide +kernel))
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p28277 : Nat.Prime 28277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7069, 1)]) (.cons p2 (.cons p7069 .nil)) (by decide +kernel)
private theorem p4807091 : Nat.Prime 4807091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (28277, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p28277 .nil)))) (by decide +kernel)
private theorem p9614183 : Nat.Prime 9614183 :=
  certified_prime (a:=5) (f:=[(2, 1), (4807091, 1)]) (.cons p2 (.cons p4807091 .nil)) (by decide +kernel)
private theorem p5710824703 : Nat.Prime 5710824703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (9614183, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9614183 .nil)))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p40759 : Nat.Prime 40759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p6793 .nil))) (by decide +kernel)
private theorem p67986013 : Nat.Prime 67986013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (40759, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p40759 .nil)))) (by decide +kernel)
private theorem p5710825093 : Nat.Prime 5710825093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (67986013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67986013 .nil)))) (by decide +kernel)
private theorem row18891 : Covered 18891 18892 :=
  one (certified_pair (j:=18891) (d:=195) p5710824703 p5710825093 (by decide +kernel))
private theorem p52183 : Nat.Prime 52183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p223 .nil)))) (by decide +kernel)
private theorem p5711429351 : Nat.Prime 5711429351 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (199, 1), (52183, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p199 (.cons p52183 .nil))))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p1427857399 : Nat.Prime 1427857399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (29, 1), (43, 1), (5783, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p43 (.cons p5783 .nil)))))) (by decide +kernel)
private theorem p5711429597 : Nat.Prime 5711429597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1427857399, 1)]) (.cons p2 (.cons p1427857399 .nil)) (by decide +kernel)
private theorem row18892 : Covered 18892 18893 :=
  one (certified_pair (j:=18892) (d:=123) p5711429351 p5711429597 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p109846801 : Nat.Prime 109846801 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 2), (7, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1453 .nil))))) (by decide +kernel)
private theorem p5712033653 : Nat.Prime 5712033653 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (109846801, 1)]) (.cons p2 (.cons p13 (.cons p109846801 .nil))) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p5712034511 : Nat.Prime 5712034511 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (61, 1), (6053, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p61 (.cons p6053 .nil))))))) (by decide +kernel)
private theorem row18893 : Covered 18893 18894 :=
  one (certified_pair (j:=18893) (d:=429) p5712033653 p5712034511 (by decide +kernel))
private theorem p2356699 : Nat.Prime 2356699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (7411, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p7411 .nil)))) (by decide +kernel)
private theorem p5712638377 : Nat.Prime 5712638377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (101, 1), (2356699, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p2356699 .nil)))) (by decide +kernel)
private theorem p575987 : Nat.Prime 575987 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (2969, 1)]) (.cons p2 (.cons p97 (.cons p2969 .nil))) (by decide +kernel)
private theorem p5712639067 : Nat.Prime 5712639067 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (29, 1), (575987, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p575987 .nil))))) (by decide +kernel)
private theorem row18894 : Covered 18894 18895 :=
  one (certified_pair (j:=18894) (d:=345) p5712638377 p5712639067 (by decide +kernel))
private theorem p229153 : Nat.Prime 229153 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p10541039 : Nat.Prime 10541039 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (229153, 1)]) (.cons p2 (.cons p23 (.cons p229153 .nil))) (by decide +kernel)
private theorem p5713243139 : Nat.Prime 5713243139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (271, 1), (10541039, 1)]) (.cons p2 (.cons p271 (.cons p10541039 .nil))) (by decide +kernel)
private theorem p1594097 : Nat.Prime 1594097 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (43, 1), (331, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p331 .nil)))) (by decide +kernel)
private theorem p5713243649 : Nat.Prime 5713243649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (7, 1), (1594097, 1)]) (.cons p2 (.cons p7 (.cons p1594097 .nil))) (by decide +kernel)
private theorem row18895 : Covered 18895 18896 :=
  one (certified_pair (j:=18895) (d:=255) p5713243139 p5713243649 (by decide +kernel))
private theorem p10711 : Nat.Prime 10711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p6597977 : Nat.Prime 6597977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (10711, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p10711 .nil)))) (by decide +kernel)
private theorem p5713848083 : Nat.Prime 5713848083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (433, 1), (6597977, 1)]) (.cons p2 (.cons p433 (.cons p6597977 .nil))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p5713848113 : Nat.Prime 5713848113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (757, 1), (3547, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p757 (.cons p3547 .nil))))) (by decide +kernel)
private theorem row18896 : Covered 18896 18897 :=
  one (certified_pair (j:=18896) (d:=15) p5713848083 p5713848113 (by decide +kernel))
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p5714452801 : Nat.Prime 5714452801 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 6), (3, 4), (5, 2), (7, 1), (6299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6299 .nil))))) (by decide +kernel)
private theorem p43037 : Nat.Prime 43037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p53 .nil)))) (by decide +kernel)
private theorem p952408811 : Nat.Prime 952408811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2213, 1), (43037, 1)]) (.cons p2 (.cons p5 (.cons p2213 (.cons p43037 .nil)))) (by decide +kernel)
private theorem p5714452867 : Nat.Prime 5714452867 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (952408811, 1)]) (.cons p2 (.cons p3 (.cons p952408811 .nil))) (by decide +kernel)
private theorem row18897 : Covered 18897 18898 :=
  one (certified_pair (j:=18897) (d:=33) p5714452801 p5714452867 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30637 : Nat.Prime 30637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p183823 : Nat.Prime 183823 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (30637, 1)]) (.cons p2 (.cons p3 (.cons p30637 .nil))) (by decide +kernel)
private theorem p5715057071 : Nat.Prime 5715057071 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (3109, 1), (183823, 1)]) (.cons p2 (.cons p5 (.cons p3109 (.cons p183823 .nil)))) (by decide +kernel)
private theorem p2583661 : Nat.Prime 2583661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p149 .nil))))) (by decide +kernel)
private theorem p5715058133 : Nat.Prime 5715058133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (2583661, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p2583661 .nil)))) (by decide +kernel)
private theorem row18898 : Covered 18898 18899 :=
  one (certified_pair (j:=18898) (d:=531) p5715057071 p5715058133 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p5715662261 : Nat.Prime 5715662261 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (491, 1), (7559, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p491 (.cons p7559 .nil)))))) (by decide +kernel)
private theorem p281893 : Nat.Prime 281893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 .nil)))) (by decide +kernel)
private theorem p77238683 : Nat.Prime 77238683 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (281893, 1)]) (.cons p2 (.cons p137 (.cons p281893 .nil))) (by decide +kernel)
private theorem p5715662543 : Nat.Prime 5715662543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (77238683, 1)]) (.cons p2 (.cons p37 (.cons p77238683 .nil))) (by decide +kernel)
private theorem row18899 : Covered 18899 18900 :=
  one (certified_pair (j:=18899) (d:=141) p5715662261 p5715662543 (by decide +kernel))
private theorem p105856799 : Nat.Prime 105856799 :=
  certified_prime (a:=11) (f:=[(2, 1), (43, 1), (293, 1), (4201, 1)]) (.cons p2 (.cons p43 (.cons p293 (.cons p4201 .nil)))) (by decide +kernel)
private theorem p5716267147 : Nat.Prime 5716267147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (105856799, 1)]) (.cons p2 (.cons p3 (.cons p105856799 .nil))) (by decide +kernel)
private theorem p1536631 : Nat.Prime 1536631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p5716267321 : Nat.Prime 5716267321 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (1536631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1536631 .nil))))) (by decide +kernel)
private theorem row18900 : Covered 18900 18901 :=
  one (certified_pair (j:=18900) (d:=87) p5716267147 p5716267321 (by decide +kernel))
private theorem p152093 : Nat.Prime 152093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (809, 1)]) (.cons p2 (.cons p47 (.cons p809 .nil))) (by decide +kernel)
private theorem p2858435843 : Nat.Prime 2858435843 :=
  certified_prime (a:=2) (f:=[(2, 1), (9397, 1), (152093, 1)]) (.cons p2 (.cons p9397 (.cons p152093 .nil))) (by decide +kernel)
private theorem p5716871687 : Nat.Prime 5716871687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2858435843, 1)]) (.cons p2 (.cons p2858435843 .nil)) (by decide +kernel)
private theorem p667547 : Nat.Prime 667547 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (1597, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p5716872509 : Nat.Prime 5716872509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2141, 1), (667547, 1)]) (.cons p2 (.cons p2141 (.cons p667547 .nil))) (by decide +kernel)
private theorem row18901 : Covered 18901 18902 :=
  one (certified_pair (j:=18901) (d:=411) p5716871687 p5716872509 (by decide +kernel))
private theorem p5717476421 : Nat.Prime 5717476421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (641, 1), (7559, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p641 (.cons p7559 .nil))))) (by decide +kernel)
private theorem p46507 : Nat.Prime 46507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p337 .nil)))) (by decide +kernel)
private theorem p61469 : Nat.Prime 61469 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (127, 1)]) (.cons p2 (.cons p11 (.cons p127 .nil))) (by decide +kernel)
private theorem p5717477567 : Nat.Prime 5717477567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (46507, 1), (61469, 1)]) (.cons p2 (.cons p46507 (.cons p61469 .nil))) (by decide +kernel)
private theorem row18902 : Covered 18902 18903 :=
  one (certified_pair (j:=18902) (d:=573) p5717476421 p5717477567 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p953013641 : Nat.Prime 953013641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3167, 1), (7523, 1)]) (.cons p2 (.cons p5 (.cons p3167 (.cons p7523 .nil)))) (by decide +kernel)
private theorem p5718081847 : Nat.Prime 5718081847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (953013641, 1)]) (.cons p2 (.cons p3 (.cons p953013641 .nil))) (by decide +kernel)
private theorem p5718081997 : Nat.Prime 5718081997 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (11, 2), (19, 1), (59, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p59 (.cons p1171 .nil)))))) (by decide +kernel)
private theorem row18903 : Covered 18903 18904 :=
  one (certified_pair (j:=18903) (d:=75) p5718081847 p5718081997 (by decide +kernel))
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p12893 : Nat.Prime 12893 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (293, 1)]) (.cons p2 (.cons p11 (.cons p293 .nil))) (by decide +kernel)
private theorem p77359 : Nat.Prime 77359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12893, 1)]) (.cons p2 (.cons p3 (.cons p12893 .nil))) (by decide +kernel)
private theorem p5718686717 : Nat.Prime 5718686717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (18481, 1), (77359, 1)]) (.cons p2 (.cons p18481 (.cons p77359 .nil))) (by decide +kernel)
private theorem p23081 : Nat.Prime 23081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p577 .nil))) (by decide +kernel)
private theorem p5718687047 : Nat.Prime 5718687047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 2), (67, 1), (23081, 1)]) (.cons p2 (.cons p43 (.cons p67 (.cons p23081 .nil)))) (by decide +kernel)
private theorem row18904 : Covered 18904 18905 :=
  one (certified_pair (j:=18904) (d:=165) p5718686717 p5718687047 (by decide +kernel))
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p2859645923 : Nat.Prime 2859645923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (839, 1), (14321, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p839 (.cons p14321 .nil))))) (by decide +kernel)
private theorem p5719291847 : Nat.Prime 5719291847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2859645923, 1)]) (.cons p2 (.cons p2859645923 .nil)) (by decide +kernel)
private theorem p103423 : Nat.Prime 103423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1567 .nil)))) (by decide +kernel)
private theorem p5719291901 : Nat.Prime 5719291901 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (79, 1), (103423, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p103423 .nil))))) (by decide +kernel)
private theorem row18905 : Covered 18905 18906 :=
  one (certified_pair (j:=18905) (d:=27) p5719291847 p5719291901 (by decide +kernel))
private theorem p38011 : Nat.Prime 38011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p181 .nil))))) (by decide +kernel)
private theorem p7222091 : Nat.Prime 7222091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (38011, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p38011 .nil)))) (by decide +kernel)
private theorem p5719896073 : Nat.Prime 5719896073 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (7222091, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7222091 .nil)))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p5719897723 : Nat.Prime 5719897723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (599, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p599 (.cons p1879 .nil)))))) (by decide +kernel)
private theorem row18906 : Covered 18906 18907 :=
  one (certified_pair (j:=18906) (d:=825) p5719896073 p5719897723 (by decide +kernel))
private theorem p71506273 : Nat.Prime 71506273 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (19, 1), (197, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p197 (.cons p199 .nil))))) (by decide +kernel)
private theorem p715062731 : Nat.Prime 715062731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (71506273, 1)]) (.cons p2 (.cons p5 (.cons p71506273 .nil))) (by decide +kernel)
private theorem p5720501849 : Nat.Prime 5720501849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (715062731, 1)]) (.cons p2 (.cons p715062731 .nil)) (by decide +kernel)
private theorem p48478831 : Nat.Prime 48478831 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (641, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 (.cons p2521 .nil))))) (by decide +kernel)
private theorem p5720502059 : Nat.Prime 5720502059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (48478831, 1)]) (.cons p2 (.cons p59 (.cons p48478831 .nil))) (by decide +kernel)
private theorem row18907 : Covered 18907 18908 :=
  one (certified_pair (j:=18907) (d:=105) p5720501849 p5720502059 (by decide +kernel))
private theorem p204325249 : Nat.Prime 204325249 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (37, 1), (73, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 (.cons p197 .nil))))) (by decide +kernel)
private theorem p5721106973 : Nat.Prime 5721106973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (204325249, 1)]) (.cons p2 (.cons p7 (.cons p204325249 .nil))) (by decide +kernel)
private theorem p53993 : Nat.Prime 53993 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (397, 1)]) (.cons p2 (.cons p17 (.cons p397 .nil))) (by decide +kernel)
private theorem p647917 : Nat.Prime 647917 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (53993, 1)]) (.cons p2 (.cons p3 (.cons p53993 .nil))) (by decide +kernel)
private theorem p5721107111 : Nat.Prime 5721107111 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (883, 1), (647917, 1)]) (.cons p2 (.cons p5 (.cons p883 (.cons p647917 .nil)))) (by decide +kernel)
private theorem row18908 : Covered 18908 18909 :=
  one (certified_pair (j:=18908) (d:=69) p5721106973 p5721107111 (by decide +kernel))
private theorem p1425439 : Nat.Prime 1425439 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 5), (7, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p419 .nil)))) (by decide +kernel)
private theorem p5721712147 : Nat.Prime 5721712147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (223, 1), (1425439, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p1425439 .nil)))) (by decide +kernel)
private theorem p28751 : Nat.Prime 28751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 4), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p172507 : Nat.Prime 172507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (28751, 1)]) (.cons p2 (.cons p3 (.cons p28751 .nil))) (by decide +kernel)
private theorem p5721712177 : Nat.Prime 5721712177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (691, 1), (172507, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p172507 .nil)))) (by decide +kernel)
private theorem row18909 : Covered 18909 18910 :=
  one (certified_pair (j:=18909) (d:=15) p5721712147 p5721712177 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p25097 : Nat.Prime 25097 :=
  certified_prime (a:=3) (f:=[(2, 3), (3137, 1)]) (.cons p2 (.cons p3137 .nil)) (by decide +kernel)
private theorem p5722316777 : Nat.Prime 5722316777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (2591, 1), (25097, 1)]) (.cons p2 (.cons p11 (.cons p2591 (.cons p25097 .nil)))) (by decide +kernel)
private theorem p30181 : Nat.Prime 30181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p28611589 : Nat.Prime 28611589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (30181, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p30181 .nil)))) (by decide +kernel)
private theorem p114446357 : Nat.Prime 114446357 :=
  certified_prime (a:=2) (f:=[(2, 2), (28611589, 1)]) (.cons p2 (.cons p28611589 .nil)) (by decide +kernel)
private theorem p5722317851 : Nat.Prime 5722317851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (114446357, 1)]) (.cons p2 (.cons p5 (.cons p114446357 .nil))) (by decide +kernel)
private theorem row18910 : Covered 18910 18911 :=
  one (certified_pair (j:=18910) (d:=537) p5722316777 p5722317851 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p15647 : Nat.Prime 15647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7823, 1)]) (.cons p2 (.cons p7823 .nil)) (by decide +kernel)
private theorem p8199029 : Nat.Prime 8199029 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (15647, 1)]) (.cons p2 (.cons p131 (.cons p15647 .nil))) (by decide +kernel)
private theorem p5722922243 : Nat.Prime 5722922243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (349, 1), (8199029, 1)]) (.cons p2 (.cons p349 (.cons p8199029 .nil))) (by decide +kernel)
private theorem p5009 : Nat.Prime 5009 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1)]) (.cons p2 (.cons p313 .nil)) (by decide +kernel)
private theorem p5722922753 : Nat.Prime 5722922753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (4463, 1), (5009, 1)]) (.cons p2 (.cons p4463 (.cons p5009 .nil))) (by decide +kernel)
private theorem row18911 : Covered 18911 18912 :=
  one (certified_pair (j:=18911) (d:=255) p5722922243 p5722922753 (by decide +kernel))
private theorem p57241 : Nat.Prime 57241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5723527591 : Nat.Prime 5723527591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (101, 1), (57241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p101 (.cons p57241 .nil)))))) (by decide +kernel)
private theorem p5723527837 : Nat.Prime 5723527837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (47, 2), (977, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p47 (.cons p977 .nil)))))) (by decide +kernel)
private theorem row18912 : Covered 18912 18913 :=
  one (certified_pair (j:=18912) (d:=123) p5723527591 p5723527837 (by decide +kernel))
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5724132893 : Nat.Prime 5724132893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (311, 1), (823, 1), (5591, 1)]) (.cons p2 (.cons p311 (.cons p823 (.cons p5591 .nil)))) (by decide +kernel)
private theorem p140263 : Nat.Prime 140263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p241 .nil)))) (by decide +kernel)
private theorem p5724133031 : Nat.Prime 5724133031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (53, 1), (140263, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p140263 .nil)))))) (by decide +kernel)
private theorem row18913 : Covered 18913 18914 :=
  one (certified_pair (j:=18913) (d:=69) p5724132893 p5724133031 (by decide +kernel))
private theorem p30130201 : Nat.Prime 30130201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (19, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p881 .nil))))) (by decide +kernel)
private theorem p5724738191 : Nat.Prime 5724738191 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (30130201, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p30130201 .nil)))) (by decide +kernel)
private theorem p51229 : Nat.Prime 51229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p5724738293 : Nat.Prime 5724738293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (307, 1), (51229, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p307 (.cons p51229 .nil))))) (by decide +kernel)
private theorem row18914 : Covered 18914 18915 :=
  one (certified_pair (j:=18914) (d:=51) p5724738191 p5724738293 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p177431 : Nat.Prime 177431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (1613, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p5725343509 : Nat.Prime 5725343509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (2689, 1), (177431, 1)]) (.cons p2 (.cons p3 (.cons p2689 (.cons p177431 .nil)))) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p622049 : Nat.Prime 622049 :=
  certified_prime (a:=6) (f:=[(2, 5), (7, 1), (2777, 1)]) (.cons p2 (.cons p7 (.cons p2777 .nil))) (by decide +kernel)
private theorem p1244099 : Nat.Prime 1244099 :=
  certified_prime (a:=2) (f:=[(2, 1), (622049, 1)]) (.cons p2 (.cons p622049 .nil)) (by decide +kernel)
private theorem p5725343599 : Nat.Prime 5725343599 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (1244099, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p1244099 .nil))))) (by decide +kernel)
private theorem row18915 : Covered 18915 18916 :=
  one (certified_pair (j:=18915) (d:=45) p5725343509 p5725343599 (by decide +kernel))
private theorem p18913 : Nat.Prime 18913 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p5725948577 : Nat.Prime 5725948577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (9461, 1), (18913, 1)]) (.cons p2 (.cons p9461 (.cons p18913 .nil))) (by decide +kernel)
private theorem p3174029 : Nat.Prime 3174029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (31, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 (.cons p179 .nil))))) (by decide +kernel)
private theorem p6348059 : Nat.Prime 6348059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3174029, 1)]) (.cons p2 (.cons p3174029 .nil)) (by decide +kernel)
private theorem p5725949219 : Nat.Prime 5725949219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (6348059, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p6348059 .nil)))) (by decide +kernel)
private theorem row18916 : Covered 18916 18917 :=
  one (certified_pair (j:=18916) (d:=321) p5725948577 p5725949219 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p18899 : Nat.Prime 18899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (859, 1)]) (.cons p2 (.cons p11 (.cons p859 .nil))) (by decide +kernel)
private theorem p37799 : Nat.Prime 37799 :=
  certified_prime (a:=11) (f:=[(2, 1), (18899, 1)]) (.cons p2 (.cons p18899 .nil)) (by decide +kernel)
private theorem p1133971 : Nat.Prime 1133971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (37799, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37799 .nil)))) (by decide +kernel)
private theorem p5726553551 : Nat.Prime 5726553551 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (101, 1), (1133971, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p1133971 .nil)))) (by decide +kernel)
private theorem p50647 : Nat.Prime 50647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p367 .nil)))) (by decide +kernel)
private theorem p5726554997 : Nat.Prime 5726554997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (1229, 1), (50647, 1)]) (.cons p2 (.cons p23 (.cons p1229 (.cons p50647 .nil)))) (by decide +kernel)
private theorem row18917 : Covered 18917 18918 :=
  one (certified_pair (j:=18917) (d:=723) p5726553551 p5726554997 (by decide +kernel))
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p5727159547 : Nat.Prime 5727159547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (5147, 1), (10909, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5147 (.cons p10909 .nil))))) (by decide +kernel)
private theorem p99679 : Nat.Prime 99679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p449 .nil)))) (by decide +kernel)
private theorem p1794223 : Nat.Prime 1794223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (99679, 1)]) (.cons p2 (.cons p3 (.cons p99679 .nil))) (by decide +kernel)
private theorem p5727159817 : Nat.Prime 5727159817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (1794223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1794223 .nil))))) (by decide +kernel)
private theorem row18918 : Covered 18918 18919 :=
  one (certified_pair (j:=18918) (d:=135) p5727159547 p5727159817 (by decide +kernel))
private theorem p1006637 : Nat.Prime 1006637 :=
  certified_prime (a:=2) (f:=[(2, 2), (359, 1), (701, 1)]) (.cons p2 (.cons p359 (.cons p701 .nil))) (by decide +kernel)
private theorem p5727764531 : Nat.Prime 5727764531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (569, 1), (1006637, 1)]) (.cons p2 (.cons p5 (.cons p569 (.cons p1006637 .nil)))) (by decide +kernel)
private theorem p25541 : Nat.Prime 25541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p1277 .nil))) (by decide +kernel)
private theorem p204329 : Nat.Prime 204329 :=
  certified_prime (a:=3) (f:=[(2, 3), (25541, 1)]) (.cons p2 (.cons p25541 .nil)) (by decide +kernel)
private theorem p408659 : Nat.Prime 408659 :=
  certified_prime (a:=2) (f:=[(2, 1), (204329, 1)]) (.cons p2 (.cons p204329 .nil)) (by decide +kernel)
private theorem p4903909 : Nat.Prime 4903909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (408659, 1)]) (.cons p2 (.cons p3 (.cons p408659 .nil))) (by decide +kernel)
private theorem p5727765713 : Nat.Prime 5727765713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (73, 1), (4903909, 1)]) (.cons p2 (.cons p73 (.cons p4903909 .nil))) (by decide +kernel)
private theorem row18919 : Covered 18919 18920 :=
  one (certified_pair (j:=18919) (d:=591) p5727764531 p5727765713 (by decide +kernel))
private theorem p300229 : Nat.Prime 300229 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (127, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p197 .nil)))) (by decide +kernel)
private theorem p5404123 : Nat.Prime 5404123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (300229, 1)]) (.cons p2 (.cons p3 (.cons p300229 .nil))) (by decide +kernel)
private theorem p5728370381 : Nat.Prime 5728370381 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (53, 1), (5404123, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p5404123 .nil)))) (by decide +kernel)
private theorem p11443 : Nat.Prime 11443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p1144301 : Nat.Prime 1144301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11443, 1)]) (.cons p2 (.cons p5 (.cons p11443 .nil))) (by decide +kernel)
private theorem p5728370807 : Nat.Prime 5728370807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2503, 1), (1144301, 1)]) (.cons p2 (.cons p2503 (.cons p1144301 .nil))) (by decide +kernel)
private theorem row18920 : Covered 18920 18921 :=
  one (certified_pair (j:=18920) (d:=213) p5728370381 p5728370807 (by decide +kernel))
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8231287 : Nat.Prime 8231287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (8521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p8521 .nil))))) (by decide +kernel)
private theorem p5728975753 : Nat.Prime 5728975753 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 1), (29, 1), (8231287, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p8231287 .nil)))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p12379 : Nat.Prime 12379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem p5728976443 : Nat.Prime 5728976443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (3673, 1), (12379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3673 (.cons p12379 .nil))))) (by decide +kernel)
private theorem row18921 : Covered 18921 18922 :=
  one (certified_pair (j:=18921) (d:=345) p5728975753 p5728976443 (by decide +kernel))
private theorem p11173 : Nat.Prime 11173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p36629 : Nat.Prime 36629 :=
  certified_prime (a:=2) (f:=[(2, 2), (9157, 1)]) (.cons p2 (.cons p9157 .nil)) (by decide +kernel)
private theorem p5729581439 : Nat.Prime 5729581439 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11173, 1), (36629, 1)]) (.cons p2 (.cons p7 (.cons p11173 (.cons p36629 .nil)))) (by decide +kernel)
private theorem p32533 : Nat.Prime 32533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p44029 : Nat.Prime 44029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1223, 1)]) (.cons p2 (.cons p3 (.cons p1223 .nil))) (by decide +kernel)
private theorem p5729581829 : Nat.Prime 5729581829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (32533, 1), (44029, 1)]) (.cons p2 (.cons p32533 (.cons p44029 .nil))) (by decide +kernel)
private theorem row18922 : Covered 18922 18923 :=
  one (certified_pair (j:=18922) (d:=195) p5729581439 p5729581829 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p16007 : Nat.Prime 16007 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (151, 1)]) (.cons p2 (.cons p53 (.cons p151 .nil))) (by decide +kernel)
private theorem p5730185861 : Nat.Prime 5730185861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (2557, 1), (16007, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2557 (.cons p16007 .nil))))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5730188543 : Nat.Prime 5730188543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (139, 1), (599, 1), (2647, 1)]) (.cons p2 (.cons p13 (.cons p139 (.cons p599 (.cons p2647 .nil))))) (by decide +kernel)
private theorem row18923 : Covered 18923 18924 :=
  one (certified_pair (j:=18923) (d:=1341) p5730185861 p5730188543 (by decide +kernel))
private theorem p1038187 : Nat.Prime 1038187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p421 .nil)))) (by decide +kernel)
private theorem p5730792241 : Nat.Prime 5730792241 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (1038187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1038187 .nil))))) (by decide +kernel)
private theorem p5730793363 : Nat.Prime 5730793363 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (31, 1), (479, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p479 (.cons p1021 .nil)))))) (by decide +kernel)
private theorem row18924 : Covered 18924 18925 :=
  one (certified_pair (j:=18924) (d:=561) p5730792241 p5730793363 (by decide +kernel))
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p126131 : Nat.Prime 126131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12613, 1)]) (.cons p2 (.cons p5 (.cons p12613 .nil))) (by decide +kernel)
private theorem p1009049 : Nat.Prime 1009049 :=
  certified_prime (a:=3) (f:=[(2, 3), (126131, 1)]) (.cons p2 (.cons p126131 .nil)) (by decide +kernel)
private theorem p286569917 : Nat.Prime 286569917 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (1009049, 1)]) (.cons p2 (.cons p71 (.cons p1009049 .nil))) (by decide +kernel)
private theorem p5731398341 : Nat.Prime 5731398341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (286569917, 1)]) (.cons p2 (.cons p5 (.cons p286569917 .nil))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p28019 : Nat.Prime 28019 :=
  certified_prime (a:=2) (f:=[(2, 1), (14009, 1)]) (.cons p2 (.cons p14009 .nil)) (by decide +kernel)
private theorem p5731398527 : Nat.Prime 5731398527 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (7, 1), (19, 1), (769, 1), (28019, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p769 (.cons p28019 .nil))))) (by decide +kernel)
private theorem row18925 : Covered 18925 18926 :=
  one (certified_pair (j:=18925) (d:=93) p5731398341 p5731398527 (by decide +kernel))
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p417541 : Nat.Prime 417541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (6959, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6959 .nil)))) (by decide +kernel)
private theorem p5010493 : Nat.Prime 5010493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (417541, 1)]) (.cons p2 (.cons p3 (.cons p417541 .nil))) (by decide +kernel)
private theorem p5732003993 : Nat.Prime 5732003993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (5010493, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p5010493 .nil)))) (by decide +kernel)
private theorem p2042767 : Nat.Prime 2042767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p181 .nil))))) (by decide +kernel)
private theorem p5732004203 : Nat.Prime 5732004203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (61, 1), (2042767, 1)]) (.cons p2 (.cons p23 (.cons p61 (.cons p2042767 .nil)))) (by decide +kernel)
private theorem row18926 : Covered 18926 18927 :=
  one (certified_pair (j:=18926) (d:=105) p5732003993 p5732004203 (by decide +kernel))
private theorem p278147 : Nat.Prime 278147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (47, 1), (269, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p269 .nil)))) (by decide +kernel)
private theorem p5732609671 : Nat.Prime 5732609671 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (229, 1), (278147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p278147 .nil))))) (by decide +kernel)
private theorem p5732609917 : Nat.Prime 5732609917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (29, 1), (137, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p29 (.cons p137 (.cons p643 .nil))))))) (by decide +kernel)
private theorem row18927 : Covered 18927 18928 :=
  one (certified_pair (j:=18927) (d:=123) p5732609671 p5732609917 (by decide +kernel))
private theorem p2239537 : Nat.Prime 2239537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (37, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p97 .nil))))) (by decide +kernel)
private theorem p8958149 : Nat.Prime 8958149 :=
  certified_prime (a:=2) (f:=[(2, 2), (2239537, 1)]) (.cons p2 (.cons p2239537 .nil)) (by decide +kernel)
private theorem p71665193 : Nat.Prime 71665193 :=
  certified_prime (a:=3) (f:=[(2, 3), (8958149, 1)]) (.cons p2 (.cons p8958149 .nil)) (by decide +kernel)
private theorem p5733215441 : Nat.Prime 5733215441 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (71665193, 1)]) (.cons p2 (.cons p5 (.cons p71665193 .nil))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p2866607801 : Nat.Prime 2866607801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 2), (73, 1), (4007, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p4007 .nil))))) (by decide +kernel)
private theorem p5733215603 : Nat.Prime 5733215603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2866607801, 1)]) (.cons p2 (.cons p2866607801 .nil)) (by decide +kernel)
private theorem row18928 : Covered 18928 18929 :=
  one (certified_pair (j:=18928) (d:=81) p5733215441 p5733215603 (by decide +kernel))
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p69911 : Nat.Prime 69911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6991, 1)]) (.cons p2 (.cons p5 (.cons p6991 .nil))) (by decide +kernel)
private theorem p5733820577 : Nat.Prime 5733820577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (233, 1), (69911, 1)]) (.cons p2 (.cons p11 (.cons p233 (.cons p69911 .nil)))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p5733821987 : Nat.Prime 5733821987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (163, 1), (4159, 1), (4229, 1)]) (.cons p2 (.cons p163 (.cons p4159 (.cons p4229 .nil)))) (by decide +kernel)
private theorem row18929 : Covered 18929 18930 :=
  one (certified_pair (j:=18929) (d:=705) p5733820577 p5733821987 (by decide +kernel))
private theorem p102481 : Nat.Prime 102481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p5734426837 : Nat.Prime 5734426837 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (4663, 1), (102481, 1)]) (.cons p2 (.cons p3 (.cons p4663 (.cons p102481 .nil)))) (by decide +kernel)
private theorem p601093 : Nat.Prime 601093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (59, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p283 .nil)))) (by decide +kernel)
private theorem p63715859 : Nat.Prime 63715859 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (601093, 1)]) (.cons p2 (.cons p53 (.cons p601093 .nil))) (by decide +kernel)
private theorem p5734427311 : Nat.Prime 5734427311 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (63715859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p63715859 .nil)))) (by decide +kernel)
private theorem row18930 : Covered 18930 18931 :=
  one (certified_pair (j:=18930) (d:=237) p5734426837 p5734427311 (by decide +kernel))
private theorem p150921917 : Nat.Prime 150921917 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (43, 1), (79, 1), (383, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p79 (.cons p383 .nil))))) (by decide +kernel)
private theorem p5735032847 : Nat.Prime 5735032847 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (19, 1), (150921917, 1)]) (.cons p2 (.cons p19 (.cons p150921917 .nil))) (by decide +kernel)
private theorem p12547 : Nat.Prime 12547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5735032949 : Nat.Prime 5735032949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (229, 1), (499, 1), (12547, 1)]) (.cons p2 (.cons p229 (.cons p499 (.cons p12547 .nil)))) (by decide +kernel)
private theorem row18931 : Covered 18931 18932 :=
  one (certified_pair (j:=18931) (d:=51) p5735032847 p5735032949 (by decide +kernel))
private theorem p20143 : Nat.Prime 20143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p5735638679 : Nat.Prime 5735638679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (43, 2), (20143, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p20143 .nil))))) (by decide +kernel)
private theorem p12451 : Nat.Prime 12451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p522943 : Nat.Prime 522943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (12451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12451 .nil)))) (by decide +kernel)
private theorem p1433909707 : Nat.Prime 1433909707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (457, 1), (522943, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p522943 .nil)))) (by decide +kernel)
private theorem p5735638829 : Nat.Prime 5735638829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1433909707, 1)]) (.cons p2 (.cons p1433909707 .nil)) (by decide +kernel)
private theorem row18932 : Covered 18932 18933 :=
  one (certified_pair (j:=18932) (d:=75) p5735638679 p5735638829 (by decide +kernel))
private theorem p237821 : Nat.Prime 237821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p47 .nil))))) (by decide +kernel)
private theorem p2853853 : Nat.Prime 2853853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (237821, 1)]) (.cons p2 (.cons p3 (.cons p237821 .nil))) (by decide +kernel)
private theorem p5736244531 : Nat.Prime 5736244531 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (2853853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p2853853 .nil))))) (by decide +kernel)
private theorem p5690719 : Nat.Prime 5690719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (41, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p701 .nil))))) (by decide +kernel)
private theorem p5736244753 : Nat.Prime 5736244753 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (5690719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5690719 .nil)))) (by decide +kernel)
private theorem row18933 : Covered 18933 18934 :=
  one (certified_pair (j:=18933) (d:=111) p5736244531 p5736244753 (by decide +kernel))
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p119299 : Nat.Prime 119299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p337 .nil)))) (by decide +kernel)
private theorem p5736850313 : Nat.Prime 5736850313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (6011, 1), (119299, 1)]) (.cons p2 (.cons p6011 (.cons p119299 .nil))) (by decide +kernel)
private theorem p5736850811 : Nat.Prime 5736850811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (503, 1), (701, 1), (1627, 1)]) (.cons p2 (.cons p5 (.cons p503 (.cons p701 (.cons p1627 .nil))))) (by decide +kernel)
private theorem row18934 : Covered 18934 18935 :=
  one (certified_pair (j:=18934) (d:=249) p5736850313 p5736850811 (by decide +kernel))
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p218287 : Nat.Prime 218287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (67, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p181 .nil)))) (by decide +kernel)
private theorem p5737455509 : Nat.Prime 5737455509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6571, 1), (218287, 1)]) (.cons p2 (.cons p6571 (.cons p218287 .nil))) (by decide +kernel)
private theorem p103553 : Nat.Prime 103553 :=
  certified_prime (a:=3) (f:=[(2, 7), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p5737457519 : Nat.Prime 5737457519 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (13, 1), (2131, 1), (103553, 1)]) (.cons p2 (.cons p13 (.cons p2131 (.cons p103553 .nil)))) (by decide +kernel)
private theorem row18935 : Covered 18935 18936 :=
  one (certified_pair (j:=18935) (d:=1005) p5737455509 p5737457519 (by decide +kernel))
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p185051 : Nat.Prime 185051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (3701, 1)]) (.cons p2 (.cons p5 (.cons p3701 .nil))) (by decide +kernel)
private theorem p7031939 : Nat.Prime 7031939 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (185051, 1)]) (.cons p2 (.cons p19 (.cons p185051 .nil))) (by decide +kernel)
private theorem p56255513 : Nat.Prime 56255513 :=
  certified_prime (a:=3) (f:=[(2, 3), (7031939, 1)]) (.cons p2 (.cons p7031939 .nil)) (by decide +kernel)
private theorem p5738062327 : Nat.Prime 5738062327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (56255513, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p56255513 .nil)))) (by decide +kernel)
private theorem p74761 : Nat.Prime 74761 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 .nil))))) (by decide +kernel)
private theorem p897133 : Nat.Prime 897133 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (74761, 1)]) (.cons p2 (.cons p3 (.cons p74761 .nil))) (by decide +kernel)
private theorem p5738062669 : Nat.Prime 5738062669 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (13, 1), (41, 1), (897133, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p897133 .nil))))) (by decide +kernel)
private theorem row18936 : Covered 18936 18937 :=
  one (certified_pair (j:=18936) (d:=171) p5738062327 p5738062669 (by decide +kernel))
private theorem p4219609 : Nat.Prime 4219609 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (109, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p5738668241 : Nat.Prime 5738668241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (4219609, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4219609 .nil)))) (by decide +kernel)
private theorem p21098047 : Nat.Prime 21098047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (59, 1), (107, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p107 (.cons p557 .nil))))) (by decide +kernel)
private theorem p2869334393 : Nat.Prime 2869334393 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (21098047, 1)]) (.cons p2 (.cons p17 (.cons p21098047 .nil))) (by decide +kernel)
private theorem p5738668787 : Nat.Prime 5738668787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2869334393, 1)]) (.cons p2 (.cons p2869334393 .nil)) (by decide +kernel)
private theorem row18937 : Covered 18937 18938 :=
  one (certified_pair (j:=18937) (d:=273) p5738668241 p5738668787 (by decide +kernel))
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p717409289 : Nat.Prime 717409289 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (167, 1), (8803, 1)]) (.cons p2 (.cons p61 (.cons p167 (.cons p8803 .nil)))) (by decide +kernel)
private theorem p5739274313 : Nat.Prime 5739274313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (717409289, 1)]) (.cons p2 (.cons p717409289 .nil)) (by decide +kernel)
private theorem p14537 : Nat.Prime 14537 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (79, 1)]) (.cons p2 (.cons p23 (.cons p79 .nil))) (by decide +kernel)
private theorem p87223 : Nat.Prime 87223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14537, 1)]) (.cons p2 (.cons p3 (.cons p14537 .nil))) (by decide +kernel)
private theorem p6105611 : Nat.Prime 6105611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (87223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p87223 .nil)))) (by decide +kernel)
private theorem p12211223 : Nat.Prime 12211223 :=
  certified_prime (a:=5) (f:=[(2, 1), (6105611, 1)]) (.cons p2 (.cons p6105611 .nil)) (by decide +kernel)
private theorem p5739274811 : Nat.Prime 5739274811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (12211223, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p12211223 .nil)))) (by decide +kernel)
private theorem row18938 : Covered 18938 18939 :=
  one (certified_pair (j:=18938) (d:=249) p5739274313 p5739274811 (by decide +kernel))
private theorem p21258817 : Nat.Prime 21258817 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (263, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p421 .nil)))) (by decide +kernel)
private theorem p5739880591 : Nat.Prime 5739880591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (21258817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21258817 .nil)))) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p5739880693 : Nat.Prime 5739880693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (1039, 1), (5059, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1039 (.cons p5059 .nil)))))) (by decide +kernel)
private theorem row18939 : Covered 18939 18940 :=
  one (certified_pair (j:=18939) (d:=51) p5739880591 p5739880693 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5740486571 : Nat.Prime 5740486571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (2129, 1), (2963, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p2129 (.cons p2963 .nil)))))) (by decide +kernel)
private theorem p758521 : Nat.Prime 758521 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (7, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p717560867 : Nat.Prime 717560867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1), (758521, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p758521 .nil)))) (by decide +kernel)
private theorem p5740486937 : Nat.Prime 5740486937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (717560867, 1)]) (.cons p2 (.cons p717560867 .nil)) (by decide +kernel)
private theorem row18940 : Covered 18940 18941 :=
  one (certified_pair (j:=18940) (d:=183) p5740486571 p5740486937 (by decide +kernel))
private theorem p35279 : Nat.Prime 35279 :=
  certified_prime (a:=29) (f:=[(2, 1), (31, 1), (569, 1)]) (.cons p2 (.cons p31 (.cons p569 .nil))) (by decide +kernel)
private theorem p5741092787 : Nat.Prime 5741092787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (569, 1), (35279, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p569 (.cons p35279 .nil))))) (by decide +kernel)
private theorem p51259759 : Nat.Prime 51259759 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (41, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p41 (.cons p997 .nil)))))) (by decide +kernel)
private theorem p5741093009 : Nat.Prime 5741093009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (51259759, 1)]) (.cons p2 (.cons p7 (.cons p51259759 .nil))) (by decide +kernel)
private theorem row18941 : Covered 18941 18942 :=
  one (certified_pair (j:=18941) (d:=111) p5741092787 p5741093009 (by decide +kernel))
private theorem p782461 : Nat.Prime 782461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p5741698819 : Nat.Prime 5741698819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1223, 1), (782461, 1)]) (.cons p2 (.cons p3 (.cons p1223 (.cons p782461 .nil)))) (by decide +kernel)
private theorem p85933 : Nat.Prime 85933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5741699329 : Nat.Prime 5741699329 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 8), (3, 2), (29, 1), (85933, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p85933 .nil)))) (by decide +kernel)
private theorem row18942 : Covered 18942 18943 :=
  one (certified_pair (j:=18942) (d:=255) p5741698819 p5741699329 (by decide +kernel))
private theorem p297067 : Nat.Prime 297067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p643 .nil))))) (by decide +kernel)
private theorem p5742305111 : Nat.Prime 5742305111 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (1933, 1), (297067, 1)]) (.cons p2 (.cons p5 (.cons p1933 (.cons p297067 .nil)))) (by decide +kernel)
private theorem p19373 : Nat.Prime 19373 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (167, 1)]) (.cons p2 (.cons p29 (.cons p167 .nil))) (by decide +kernel)
private theorem p38747 : Nat.Prime 38747 :=
  certified_prime (a:=2) (f:=[(2, 1), (19373, 1)]) (.cons p2 (.cons p19373 .nil)) (by decide +kernel)
private theorem p110428951 : Nat.Prime 110428951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (38747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p38747 .nil))))) (by decide +kernel)
private theorem p5742305453 : Nat.Prime 5742305453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (110428951, 1)]) (.cons p2 (.cons p13 (.cons p110428951 .nil))) (by decide +kernel)
private theorem row18943 : Covered 18943 18944 :=
  one (certified_pair (j:=18943) (d:=171) p5742305111 p5742305453 (by decide +kernel))

theorem block18432 : Covered 18432 18944 :=
  (join (join (join (join (join (join (join (join (join row18432 row18433) (join row18434 row18435)) (join (join row18436 row18437) (join row18438 row18439))) (join (join (join row18440 row18441) (join row18442 row18443)) (join (join row18444 row18445) (join row18446 row18447)))) (join (join (join (join row18448 row18449) (join row18450 row18451)) (join (join row18452 row18453) (join row18454 row18455))) (join (join (join row18456 row18457) (join row18458 row18459)) (join (join row18460 row18461) (join row18462 row18463))))) (join (join (join (join (join row18464 row18465) (join row18466 row18467)) (join (join row18468 row18469) (join row18470 row18471))) (join (join (join row18472 row18473) (join row18474 row18475)) (join (join row18476 row18477) (join row18478 row18479)))) (join (join (join (join row18480 row18481) (join row18482 row18483)) (join (join row18484 row18485) (join row18486 row18487))) (join (join (join row18488 row18489) (join row18490 row18491)) (join (join row18492 row18493) (join row18494 row18495)))))) (join (join (join (join (join (join row18496 row18497) (join row18498 row18499)) (join (join row18500 row18501) (join row18502 row18503))) (join (join (join row18504 row18505) (join row18506 row18507)) (join (join row18508 row18509) (join row18510 row18511)))) (join (join (join (join row18512 row18513) (join row18514 row18515)) (join (join row18516 row18517) (join row18518 row18519))) (join (join (join row18520 row18521) (join row18522 row18523)) (join (join row18524 row18525) (join row18526 row18527))))) (join (join (join (join (join row18528 row18529) (join row18530 row18531)) (join (join row18532 row18533) (join row18534 row18535))) (join (join (join row18536 row18537) (join row18538 row18539)) (join (join row18540 row18541) (join row18542 row18543)))) (join (join (join (join row18544 row18545) (join row18546 row18547)) (join (join row18548 row18549) (join row18550 row18551))) (join (join (join row18552 row18553) (join row18554 row18555)) (join (join row18556 row18557) (join row18558 row18559))))))) (join (join (join (join (join (join (join row18560 row18561) (join row18562 row18563)) (join (join row18564 row18565) (join row18566 row18567))) (join (join (join row18568 row18569) (join row18570 row18571)) (join (join row18572 row18573) (join row18574 row18575)))) (join (join (join (join row18576 row18577) (join row18578 row18579)) (join (join row18580 row18581) (join row18582 row18583))) (join (join (join row18584 row18585) (join row18586 row18587)) (join (join row18588 row18589) (join row18590 row18591))))) (join (join (join (join (join row18592 row18593) (join row18594 row18595)) (join (join row18596 row18597) (join row18598 row18599))) (join (join (join row18600 row18601) (join row18602 row18603)) (join (join row18604 row18605) (join row18606 row18607)))) (join (join (join (join row18608 row18609) (join row18610 row18611)) (join (join row18612 row18613) (join row18614 row18615))) (join (join (join row18616 row18617) (join row18618 row18619)) (join (join row18620 row18621) (join row18622 row18623)))))) (join (join (join (join (join (join row18624 row18625) (join row18626 row18627)) (join (join row18628 row18629) (join row18630 row18631))) (join (join (join row18632 row18633) (join row18634 row18635)) (join (join row18636 row18637) (join row18638 row18639)))) (join (join (join (join row18640 row18641) (join row18642 row18643)) (join (join row18644 row18645) (join row18646 row18647))) (join (join (join row18648 row18649) (join row18650 row18651)) (join (join row18652 row18653) (join row18654 row18655))))) (join (join (join (join (join row18656 row18657) (join row18658 row18659)) (join (join row18660 row18661) (join row18662 row18663))) (join (join (join row18664 row18665) (join row18666 row18667)) (join (join row18668 row18669) (join row18670 row18671)))) (join (join (join (join row18672 row18673) (join row18674 row18675)) (join (join row18676 row18677) (join row18678 row18679))) (join (join (join row18680 row18681) (join row18682 row18683)) (join (join row18684 row18685) (join row18686 row18687)))))))) (join (join (join (join (join (join (join (join row18688 row18689) (join row18690 row18691)) (join (join row18692 row18693) (join row18694 row18695))) (join (join (join row18696 row18697) (join row18698 row18699)) (join (join row18700 row18701) (join row18702 row18703)))) (join (join (join (join row18704 row18705) (join row18706 row18707)) (join (join row18708 row18709) (join row18710 row18711))) (join (join (join row18712 row18713) (join row18714 row18715)) (join (join row18716 row18717) (join row18718 row18719))))) (join (join (join (join (join row18720 row18721) (join row18722 row18723)) (join (join row18724 row18725) (join row18726 row18727))) (join (join (join row18728 row18729) (join row18730 row18731)) (join (join row18732 row18733) (join row18734 row18735)))) (join (join (join (join row18736 row18737) (join row18738 row18739)) (join (join row18740 row18741) (join row18742 row18743))) (join (join (join row18744 row18745) (join row18746 row18747)) (join (join row18748 row18749) (join row18750 row18751)))))) (join (join (join (join (join (join row18752 row18753) (join row18754 row18755)) (join (join row18756 row18757) (join row18758 row18759))) (join (join (join row18760 row18761) (join row18762 row18763)) (join (join row18764 row18765) (join row18766 row18767)))) (join (join (join (join row18768 row18769) (join row18770 row18771)) (join (join row18772 row18773) (join row18774 row18775))) (join (join (join row18776 row18777) (join row18778 row18779)) (join (join row18780 row18781) (join row18782 row18783))))) (join (join (join (join (join row18784 row18785) (join row18786 row18787)) (join (join row18788 row18789) (join row18790 row18791))) (join (join (join row18792 row18793) (join row18794 row18795)) (join (join row18796 row18797) (join row18798 row18799)))) (join (join (join (join row18800 row18801) (join row18802 row18803)) (join (join row18804 row18805) (join row18806 row18807))) (join (join (join row18808 row18809) (join row18810 row18811)) (join (join row18812 row18813) (join row18814 row18815))))))) (join (join (join (join (join (join (join row18816 row18817) (join row18818 row18819)) (join (join row18820 row18821) (join row18822 row18823))) (join (join (join row18824 row18825) (join row18826 row18827)) (join (join row18828 row18829) (join row18830 row18831)))) (join (join (join (join row18832 row18833) (join row18834 row18835)) (join (join row18836 row18837) (join row18838 row18839))) (join (join (join row18840 row18841) (join row18842 row18843)) (join (join row18844 row18845) (join row18846 row18847))))) (join (join (join (join (join row18848 row18849) (join row18850 row18851)) (join (join row18852 row18853) (join row18854 row18855))) (join (join (join row18856 row18857) (join row18858 row18859)) (join (join row18860 row18861) (join row18862 row18863)))) (join (join (join (join row18864 row18865) (join row18866 row18867)) (join (join row18868 row18869) (join row18870 row18871))) (join (join (join row18872 row18873) (join row18874 row18875)) (join (join row18876 row18877) (join row18878 row18879)))))) (join (join (join (join (join (join row18880 row18881) (join row18882 row18883)) (join (join row18884 row18885) (join row18886 row18887))) (join (join (join row18888 row18889) (join row18890 row18891)) (join (join row18892 row18893) (join row18894 row18895)))) (join (join (join (join row18896 row18897) (join row18898 row18899)) (join (join row18900 row18901) (join row18902 row18903))) (join (join (join row18904 row18905) (join row18906 row18907)) (join (join row18908 row18909) (join row18910 row18911))))) (join (join (join (join (join row18912 row18913) (join row18914 row18915)) (join (join row18916 row18917) (join row18918 row18919))) (join (join (join row18920 row18921) (join row18922 row18923)) (join (join row18924 row18925) (join row18926 row18927)))) (join (join (join (join row18928 row18929) (join row18930 row18931)) (join (join row18932 row18933) (join row18934 row18935))) (join (join (join row18936 row18937) (join row18938 row18939)) (join (join row18940 row18941) (join row18942 row18943)))))))))

end Erdos470PrimePairs.Finite
