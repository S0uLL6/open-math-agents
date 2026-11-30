module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6057508577 : Nat.Prime 6057508577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (7, 2), (37, 1), (263, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p263 (.cons p397 .nil))))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p7243 : Nat.Prime 7243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p18181 : Nat.Prime 18181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p6057509219 : Nat.Prime 6057509219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (7243, 1), (18181, 1)]) (.cons p2 (.cons p23 (.cons p7243 (.cons p18181 .nil)))) (by decide +kernel)
private theorem row19456 : Covered 19456 19457 :=
  one (certified_pair (j:=19456) (d:=321) p6057508577 p6057509219 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p34421201 : Nat.Prime 34421201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (7823, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7823 .nil)))) (by decide +kernel)
private theorem p6058131377 : Nat.Prime 6058131377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (34421201, 1)]) (.cons p2 (.cons p11 (.cons p34421201 .nil))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6058131731 : Nat.Prime 6058131731 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (37, 1), (223, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p37 (.cons p223 (.cons p617 .nil))))))) (by decide +kernel)
private theorem row19457 : Covered 19457 19458 :=
  one (certified_pair (j:=19457) (d:=177) p6058131377 p6058131731 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p21737 : Nat.Prime 21737 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6058754011 : Nat.Prime 6058754011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (163, 1), (21737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p163 (.cons p21737 .nil)))))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p24943 : Nat.Prime 24943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p4157 .nil))) (by decide +kernel)
private theorem p6058754473 : Nat.Prime 6058754473 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (29, 1), (349, 1), (24943, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p349 (.cons p24943 .nil))))) (by decide +kernel)
private theorem row19458 : Covered 19458 19459 :=
  one (certified_pair (j:=19458) (d:=231) p6058754011 p6058754473 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6059376881 : Nat.Prime 6059376881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (41, 1), (419, 1), (4409, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p419 (.cons p4409 .nil))))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2627657 : Nat.Prime 2627657 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (139, 2)]) (.cons p2 (.cons p17 (.cons p139 .nil))) (by decide +kernel)
private theorem p6059377043 : Nat.Prime 6059377043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1153, 1), (2627657, 1)]) (.cons p2 (.cons p1153 (.cons p2627657 .nil))) (by decide +kernel)
private theorem row19459 : Covered 19459 19460 :=
  one (certified_pair (j:=19459) (d:=81) p6059376881 p6059377043 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p17191 : Nat.Prime 17191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p35251 : Nat.Prime 35251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6059999411 : Nat.Prime 6059999411 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (17191, 1), (35251, 1)]) (.cons p2 (.cons p5 (.cons p17191 (.cons p35251 .nil)))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p11863 : Nat.Prime 11863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (659, 1)]) (.cons p2 (.cons p3 (.cons p659 .nil))) (by decide +kernel)
private theorem p6060000017 : Nat.Prime 6060000017 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (7, 1), (4561, 1), (11863, 1)]) (.cons p2 (.cons p7 (.cons p4561 (.cons p11863 .nil)))) (by decide +kernel)
private theorem row19460 : Covered 19460 19461 :=
  one (certified_pair (j:=19460) (d:=303) p6059999411 p6060000017 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p17415581 : Nat.Prime 17415581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (13, 1), (1367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1367 .nil))))) (by decide +kernel)
private theorem p6060622189 : Nat.Prime 6060622189 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (29, 1), (17415581, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p17415581 .nil)))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p62549 : Nat.Prime 62549 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (823, 1)]) (.cons p2 (.cons p19 (.cons p823 .nil))) (by decide +kernel)
private theorem p6060622807 : Nat.Prime 6060622807 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 2), (7, 1), (769, 1), (62549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p769 (.cons p62549 .nil))))) (by decide +kernel)
private theorem row19461 : Covered 19461 19462 :=
  one (certified_pair (j:=19461) (d:=309) p6060622189 p6060622807 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4476547 : Nat.Prime 4476547 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 5), (61, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p151 .nil)))) (by decide +kernel)
private theorem p6061244639 : Nat.Prime 6061244639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (677, 1), (4476547, 1)]) (.cons p2 (.cons p677 (.cons p4476547 .nil))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p527983 : Nat.Prime 527983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p967 .nil))))) (by decide +kernel)
private theorem p5279831 : Nat.Prime 5279831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (527983, 1)]) (.cons p2 (.cons p5 (.cons p527983 .nil))) (by decide +kernel)
private theorem p6061245989 : Nat.Prime 6061245989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (5279831, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p5279831 .nil)))) (by decide +kernel)
private theorem row19462 : Covered 19462 19463 :=
  one (certified_pair (j:=19462) (d:=675) p6061244639 p6061245989 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p963731 : Nat.Prime 963731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (5669, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p5669 .nil)))) (by decide +kernel)
private theorem p6061867991 : Nat.Prime 6061867991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (37, 1), (963731, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p963731 .nil))))) (by decide +kernel)
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p116574391 : Nat.Prime 116574391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (5, 1), (15991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15991 .nil)))) (by decide +kernel)
private theorem p6061868333 : Nat.Prime 6061868333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (116574391, 1)]) (.cons p2 (.cons p13 (.cons p116574391 .nil))) (by decide +kernel)
private theorem row19463 : Covered 19463 19464 :=
  one (certified_pair (j:=19463) (d:=171) p6061867991 p6061868333 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p38862121 : Nat.Prime 38862121 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (59, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 (.cons p499 .nil)))))) (by decide +kernel)
private theorem p6062490877 : Nat.Prime 6062490877 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 2), (3, 1), (13, 1), (38862121, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p38862121 .nil)))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p36697 : Nat.Prime 36697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p336805067 : Nat.Prime 336805067 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (353, 1), (36697, 1)]) (.cons p2 (.cons p13 (.cons p353 (.cons p36697 .nil)))) (by decide +kernel)
private theorem p6062491207 : Nat.Prime 6062491207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (336805067, 1)]) (.cons p2 (.cons p3 (.cons p336805067 .nil))) (by decide +kernel)
private theorem row19464 : Covered 19464 19465 :=
  one (certified_pair (j:=19464) (d:=165) p6062490877 p6062491207 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p51637 : Nat.Prime 51637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p331 .nil)))) (by decide +kernel)
private theorem p6063113267 : Nat.Prime 6063113267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (8387, 1), (51637, 1)]) (.cons p2 (.cons p7 (.cons p8387 (.cons p51637 .nil)))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p6063114641 : Nat.Prime 6063114641 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (23, 1), (463, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p463 (.cons p647 .nil)))))) (by decide +kernel)
private theorem row19465 : Covered 19465 19466 :=
  one (certified_pair (j:=19465) (d:=687) p6063113267 p6063114641 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p278051 : Nat.Prime 278051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (67, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p83 .nil)))) (by decide +kernel)
private theorem p32253917 : Nat.Prime 32253917 :=
  certified_prime (a:=3) (f:=[(2, 2), (29, 1), (278051, 1)]) (.cons p2 (.cons p29 (.cons p278051 .nil))) (by decide +kernel)
private theorem p6063736397 : Nat.Prime 6063736397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (32253917, 1)]) (.cons p2 (.cons p47 (.cons p32253917 .nil))) (by decide +kernel)
private theorem p21089 : Nat.Prime 21089 :=
  certified_prime (a:=3) (f:=[(2, 5), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p42179 : Nat.Prime 42179 :=
  certified_prime (a:=2) (f:=[(2, 1), (21089, 1)]) (.cons p2 (.cons p21089 .nil)) (by decide +kernel)
private theorem p71881 : Nat.Prime 71881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p599 .nil)))) (by decide +kernel)
private theorem p6063737399 : Nat.Prime 6063737399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (42179, 1), (71881, 1)]) (.cons p2 (.cons p42179 (.cons p71881 .nil))) (by decide +kernel)
private theorem row19466 : Covered 19466 19467 :=
  one (certified_pair (j:=19466) (d:=501) p6063736397 p6063737399 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p29537 : Nat.Prime 29537 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p6064359619 : Nat.Prime 6064359619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1801, 1), (29537, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1801 (.cons p29537 .nil))))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10528403 : Nat.Prime 10528403 :=
  certified_prime (a:=2) (f:=[(2, 1), (811, 1), (6491, 1)]) (.cons p2 (.cons p811 (.cons p6491 .nil))) (by decide +kernel)
private theorem p6064360129 : Nat.Prime 6064360129 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 6), (3, 2), (10528403, 1)]) (.cons p2 (.cons p3 (.cons p10528403 .nil))) (by decide +kernel)
private theorem row19467 : Covered 19467 19468 :=
  one (certified_pair (j:=19467) (d:=255) p6064359619 p6064360129 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p44959 : Nat.Prime 44959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p127 .nil)))) (by decide +kernel)
private theorem p449591 : Nat.Prime 449591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (44959, 1)]) (.cons p2 (.cons p5 (.cons p44959 .nil))) (by decide +kernel)
private theorem p6064982591 : Nat.Prime 6064982591 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (71, 1), (449591, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p71 (.cons p449591 .nil))))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6064983173 : Nat.Prime 6064983173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (331, 1), (467, 1), (577, 1)]) (.cons p2 (.cons p17 (.cons p331 (.cons p467 (.cons p577 .nil))))) (by decide +kernel)
private theorem row19468 : Covered 19468 19469 :=
  one (certified_pair (j:=19468) (d:=291) p6064982591 p6064983173 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p823013 : Nat.Prime 823013 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (3373, 1)]) (.cons p2 (.cons p61 (.cons p3373 .nil))) (by decide +kernel)
private theorem p6065605811 : Nat.Prime 6065605811 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (67, 1), (823013, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p823013 .nil))))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p14683 : Nat.Prime 14683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p2447 .nil))) (by decide +kernel)
private theorem p25819 : Nat.Prime 25819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p331 .nil)))) (by decide +kernel)
private theorem p6065606033 : Nat.Prime 6065606033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (14683, 1), (25819, 1)]) (.cons p2 (.cons p14683 (.cons p25819 .nil))) (by decide +kernel)
private theorem row19469 : Covered 19469 19470 :=
  one (certified_pair (j:=19469) (d:=111) p6065605811 p6065606033 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p8496119 : Nat.Prime 8496119 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (89, 1), (809, 1)]) (.cons p2 (.cons p59 (.cons p89 (.cons p809 .nil)))) (by decide +kernel)
private theorem p6066228967 : Nat.Prime 6066228967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (8496119, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p8496119 .nil))))) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p16831 : Nat.Prime 16831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p6066229021 : Nat.Prime 6066229021 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (6007, 1), (16831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6007 (.cons p16831 .nil))))) (by decide +kernel)
private theorem row19470 : Covered 19470 19471 :=
  one (certified_pair (j:=19470) (d:=27) p6066228967 p6066229021 (by decide +kernel))
private theorem p424909 : Nat.Prime 424909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p6066850703 : Nat.Prime 6066850703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (59, 1), (424909, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p424909 .nil)))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p6066853493 : Nat.Prime 6066853493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (139, 1), (263, 1), (5927, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p263 (.cons p5927 .nil))))) (by decide +kernel)
private theorem row19471 : Covered 19471 19472 :=
  one (certified_pair (j:=19471) (d:=1395) p6066850703 p6066853493 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p30469 : Nat.Prime 30469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p2539 .nil))) (by decide +kernel)
private theorem p23887697 : Nat.Prime 23887697 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (30469, 1)]) (.cons p2 (.cons p7 (.cons p30469 .nil))) (by decide +kernel)
private theorem p6067475039 : Nat.Prime 6067475039 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (127, 1), (23887697, 1)]) (.cons p2 (.cons p127 (.cons p23887697 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p11405029 : Nat.Prime 11405029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p6067475429 : Nat.Prime 6067475429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (11405029, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p11405029 .nil)))) (by decide +kernel)
private theorem row19472 : Covered 19472 19473 :=
  one (certified_pair (j:=19472) (d:=195) p6067475039 p6067475429 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p1890373 : Nat.Prime 1890373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (14321, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14321 .nil)))) (by decide +kernel)
private theorem p6068097331 : Nat.Prime 6068097331 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (107, 1), (1890373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p1890373 .nil))))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p163543 : Nat.Prime 163543 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (97, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p281 .nil)))) (by decide +kernel)
private theorem p6068099473 : Nat.Prime 6068099473 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (773, 1), (163543, 1)]) (.cons p2 (.cons p3 (.cons p773 (.cons p163543 .nil)))) (by decide +kernel)
private theorem row19473 : Covered 19473 19474 :=
  one (certified_pair (j:=19473) (d:=1071) p6068097331 p6068099473 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p507079 : Nat.Prime 507079 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p197 .nil))))) (by decide +kernel)
private theorem p6068721473 : Nat.Prime 6068721473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (11, 1), (17, 1), (507079, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p507079 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p19919 : Nat.Prime 19919 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (433, 1)]) (.cons p2 (.cons p23 (.cons p433 .nil))) (by decide +kernel)
private theorem p15233 : Nat.Prime 15233 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p30467 : Nat.Prime 30467 :=
  certified_prime (a:=2) (f:=[(2, 1), (15233, 1)]) (.cons p2 (.cons p15233 .nil)) (by decide +kernel)
private theorem p6068721731 : Nat.Prime 6068721731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19919, 1), (30467, 1)]) (.cons p2 (.cons p5 (.cons p19919 (.cons p30467 .nil)))) (by decide +kernel)
private theorem row19474 : Covered 19474 19475 :=
  one (certified_pair (j:=19474) (d:=129) p6068721473 p6068721731 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p4847719 : Nat.Prime 4847719 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (31, 1), (67, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p67 (.cons p389 .nil))))) (by decide +kernel)
private theorem p6069344189 : Nat.Prime 6069344189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (313, 1), (4847719, 1)]) (.cons p2 (.cons p313 (.cons p4847719 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p608029 : Nat.Prime 608029 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (23, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2203 .nil)))) (by decide +kernel)
private theorem p6069345479 : Nat.Prime 6069345479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (31, 1), (608029, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 (.cons p608029 .nil))))) (by decide +kernel)
private theorem row19475 : Covered 19475 19476 :=
  one (certified_pair (j:=19475) (d:=645) p6069344189 p6069345479 (by decide +kernel))
private theorem p480143 : Nat.Prime 480143 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (59, 1), (313, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p313 .nil)))) (by decide +kernel)
private theorem p6069967807 : Nat.Prime 6069967807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (43, 1), (480143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p480143 .nil))))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6069968389 : Nat.Prime 6069968389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (11, 2), (17, 1), (89, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p89 (.cons p307 .nil)))))) (by decide +kernel)
private theorem row19476 : Covered 19476 19477 :=
  one (certified_pair (j:=19476) (d:=291) p6069967807 p6069968389 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p82035017 : Nat.Prime 82035017 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (59, 1), (3547, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p3547 .nil)))) (by decide +kernel)
private theorem p6070591259 : Nat.Prime 6070591259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (82035017, 1)]) (.cons p2 (.cons p37 (.cons p82035017 .nil))) (by decide +kernel)
private theorem p18507901 : Nat.Prime 18507901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (17, 1), (19, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p6070591529 : Nat.Prime 6070591529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (18507901, 1)]) (.cons p2 (.cons p41 (.cons p18507901 .nil))) (by decide +kernel)
private theorem row19477 : Covered 19477 19478 :=
  one (certified_pair (j:=19477) (d:=135) p6070591259 p6070591529 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p30389 : Nat.Prime 30389 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (107, 1)]) (.cons p2 (.cons p71 (.cons p107 .nil))) (by decide +kernel)
private theorem p60779 : Nat.Prime 60779 :=
  certified_prime (a:=2) (f:=[(2, 1), (30389, 1)]) (.cons p2 (.cons p30389 .nil)) (by decide +kernel)
private theorem p6071214311 : Nat.Prime 6071214311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1427, 1), (60779, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1427 (.cons p60779 .nil))))) (by decide +kernel)
private theorem p6301 : Nat.Prime 6301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p240883 : Nat.Prime 240883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p6071215133 : Nat.Prime 6071215133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6301, 1), (240883, 1)]) (.cons p2 (.cons p6301 (.cons p240883 .nil))) (by decide +kernel)
private theorem row19478 : Covered 19478 19479 :=
  one (certified_pair (j:=19478) (d:=411) p6071214311 p6071215133 (by decide +kernel))
private theorem p1011973 : Nat.Prime 1011973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p6071838001 : Nat.Prime 6071838001 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (5, 3), (1011973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1011973 .nil)))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1656257 : Nat.Prime 1656257 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (3697, 1)]) (.cons p2 (.cons p7 (.cons p3697 .nil))) (by decide +kernel)
private theorem p6071838163 : Nat.Prime 6071838163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (1656257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p1656257 .nil))))) (by decide +kernel)
private theorem row19479 : Covered 19479 19480 :=
  one (certified_pair (j:=19479) (d:=81) p6071838001 p6071838163 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p6072460997 : Nat.Prime 6072460997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (103, 1), (211, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p103 (.cons p211 (.cons p587 .nil)))))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p121449239 : Nat.Prime 121449239 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (421, 1), (1487, 1)]) (.cons p2 (.cons p97 (.cons p421 (.cons p1487 .nil)))) (by decide +kernel)
private theorem p6072461951 : Nat.Prime 6072461951 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 2), (121449239, 1)]) (.cons p2 (.cons p5 (.cons p121449239 .nil))) (by decide +kernel)
private theorem row19480 : Covered 19480 19481 :=
  one (certified_pair (j:=19480) (d:=477) p6072460997 p6072461951 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p9859 : Nat.Prime 9859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6073084847 : Nat.Prime 6073084847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (479, 1), (643, 1), (9859, 1)]) (.cons p2 (.cons p479 (.cons p643 (.cons p9859 .nil)))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p15683 : Nat.Prime 15683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7841, 1)]) (.cons p2 (.cons p7841 .nil)) (by decide +kernel)
private theorem p216895891 : Nat.Prime 216895891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (461, 1), (15683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 (.cons p15683 .nil))))) (by decide +kernel)
private theorem p6073084949 : Nat.Prime 6073084949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (216895891, 1)]) (.cons p2 (.cons p7 (.cons p216895891 .nil))) (by decide +kernel)
private theorem row19481 : Covered 19481 19482 :=
  one (certified_pair (j:=19481) (d:=51) p6073084847 p6073084949 (by decide +kernel))
private theorem p2144671 : Nat.Prime 2144671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (67, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p67 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p253071179 : Nat.Prime 253071179 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (2144671, 1)]) (.cons p2 (.cons p59 (.cons p2144671 .nil))) (by decide +kernel)
private theorem p6073708297 : Nat.Prime 6073708297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (253071179, 1)]) (.cons p2 (.cons p3 (.cons p253071179 .nil))) (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p6073708411 : Nat.Prime 6073708411 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (107, 1), (8191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p107 (.cons p8191 .nil))))))) (by decide +kernel)
private theorem row19482 : Covered 19482 19483 :=
  one (certified_pair (j:=19482) (d:=57) p6073708297 p6073708411 (by decide +kernel))
private theorem p38959 : Nat.Prime 38959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p151 .nil)))) (by decide +kernel)
private theorem p42776983 : Nat.Prime 42776983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (61, 1), (38959, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p38959 .nil)))) (by decide +kernel)
private theorem p6074331587 : Nat.Prime 6074331587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (42776983, 1)]) (.cons p2 (.cons p71 (.cons p42776983 .nil))) (by decide +kernel)
private theorem p13558777 : Nat.Prime 13558777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p6074332097 : Nat.Prime 6074332097 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (7, 1), (13558777, 1)]) (.cons p2 (.cons p7 (.cons p13558777 .nil))) (by decide +kernel)
private theorem row19483 : Covered 19483 19484 :=
  one (certified_pair (j:=19483) (d:=255) p6074331587 p6074332097 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p224201 : Nat.Prime 224201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1345207 : Nat.Prime 1345207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (224201, 1)]) (.cons p2 (.cons p3 (.cons p224201 .nil))) (by decide +kernel)
private theorem p6074954813 : Nat.Prime 6074954813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1129, 1), (1345207, 1)]) (.cons p2 (.cons p1129 (.cons p1345207 .nil))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p6074955911 : Nat.Prime 6074955911 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (307, 1), (857, 1), (2309, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p857 (.cons p2309 .nil))))) (by decide +kernel)
private theorem row19484 : Covered 19484 19485 :=
  one (certified_pair (j:=19484) (d:=549) p6074954813 p6074955911 (by decide +kernel))
private theorem p354799 : Nat.Prime 354799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p857 .nil)))) (by decide +kernel)
private theorem p6075578077 : Nat.Prime 6075578077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1427, 1), (354799, 1)]) (.cons p2 (.cons p3 (.cons p1427 (.cons p354799 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p279337 : Nat.Prime 279337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p113 .nil)))) (by decide +kernel)
private theorem p6075579751 : Nat.Prime 6075579751 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (29, 1), (279337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p279337 .nil))))) (by decide +kernel)
private theorem row19485 : Covered 19485 19486 :=
  one (certified_pair (j:=19485) (d:=837) p6075578077 p6075579751 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p34847 : Nat.Prime 34847 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p131 .nil)))) (by decide +kernel)
private theorem p6076201697 : Nat.Prime 6076201697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5449, 1), (34847, 1)]) (.cons p2 (.cons p5449 (.cons p34847 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p8909389 : Nat.Prime 8909389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (263, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p941 .nil)))) (by decide +kernel)
private theorem p6076203299 : Nat.Prime 6076203299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (8909389, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p8909389 .nil)))) (by decide +kernel)
private theorem row19486 : Covered 19486 19487 :=
  one (certified_pair (j:=19486) (d:=801) p6076201697 p6076203299 (by decide +kernel))
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p27487 : Nat.Prime 27487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (509, 1)]) (.cons p2 (.cons p3 (.cons p509 .nil))) (by decide +kernel)
private theorem p6076825961 : Nat.Prime 6076825961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (5527, 1), (27487, 1)]) (.cons p2 (.cons p5 (.cons p5527 (.cons p27487 .nil)))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1946453 : Nat.Prime 1946453 :=
  certified_prime (a:=2) (f:=[(2, 2), (463, 1), (1051, 1)]) (.cons p2 (.cons p463 (.cons p1051 .nil))) (by decide +kernel)
private theorem p6076826267 : Nat.Prime 6076826267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (223, 1), (1946453, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p1946453 .nil)))) (by decide +kernel)
private theorem row19487 : Covered 19487 19488 :=
  one (certified_pair (j:=19487) (d:=153) p6076825961 p6076826267 (by decide +kernel))
private theorem p19559 : Nat.Prime 19559 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p39119 : Nat.Prime 39119 :=
  certified_prime (a:=11) (f:=[(2, 1), (19559, 1)]) (.cons p2 (.cons p19559 .nil)) (by decide +kernel)
private theorem p6077449603 : Nat.Prime 6077449603 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (137, 1), (39119, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p39119 .nil))))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p6077449921 : Nat.Prime 6077449921 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (571, 1), (11087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p571 (.cons p11087 .nil))))) (by decide +kernel)
private theorem row19488 : Covered 19488 19489 :=
  one (certified_pair (j:=19488) (d:=159) p6077449603 p6077449921 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p6078073283 : Nat.Prime 6078073283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (223, 1), (2311, 1), (5897, 1)]) (.cons p2 (.cons p223 (.cons p2311 (.cons p5897 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p949699 : Nat.Prime 949699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (43, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p409 .nil)))) (by decide +kernel)
private theorem p6078073601 : Nat.Prime 6078073601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (5, 2), (949699, 1)]) (.cons p2 (.cons p5 (.cons p949699 .nil))) (by decide +kernel)
private theorem row19489 : Covered 19489 19490 :=
  one (certified_pair (j:=19489) (d:=159) p6078073283 p6078073601 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p64333 : Nat.Prime 64333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1787, 1)]) (.cons p2 (.cons p3 (.cons p1787 .nil))) (by decide +kernel)
private theorem p1519674127 : Nat.Prime 1519674127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (127, 1), (64333, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 (.cons p64333 .nil))))) (by decide +kernel)
private theorem p6078696509 : Nat.Prime 6078696509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1519674127, 1)]) (.cons p2 (.cons p1519674127 .nil)) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p64553 : Nat.Prime 64553 :=
  certified_prime (a:=3) (f:=[(2, 3), (8069, 1)]) (.cons p2 (.cons p8069 .nil)) (by decide +kernel)
private theorem p6078697799 : Nat.Prime 6078697799 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (197, 1), (239, 1), (64553, 1)]) (.cons p2 (.cons p197 (.cons p239 (.cons p64553 .nil)))) (by decide +kernel)
private theorem row19490 : Covered 19490 19491 :=
  one (certified_pair (j:=19490) (d:=645) p6078696509 p6078697799 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p6079320307 : Nat.Prime 6079320307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (43, 1), (971, 1), (8089, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p971 (.cons p8089 .nil))))) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p9887 : Nat.Prime 9887 :=
  certified_prime (a:=5) (f:=[(2, 1), (4943, 1)]) (.cons p2 (.cons p4943 .nil)) (by decide +kernel)
private theorem p2076271 : Nat.Prime 2076271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (9887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9887 .nil))))) (by decide +kernel)
private theorem p6079321489 : Nat.Prime 6079321489 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (61, 1), (2076271, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2076271 .nil)))) (by decide +kernel)
private theorem row19491 : Covered 19491 19492 :=
  one (certified_pair (j:=19491) (d:=591) p6079320307 p6079321489 (by decide +kernel))
private theorem p44705473 : Nat.Prime 44705473 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (29, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p31 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p6079944329 : Nat.Prime 6079944329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (44705473, 1)]) (.cons p2 (.cons p17 (.cons p44705473 .nil))) (by decide +kernel)
private theorem p159311 : Nat.Prime 159311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (89, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p179 .nil)))) (by decide +kernel)
private theorem p434281787 : Nat.Prime 434281787 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (47, 1), (159311, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p159311 .nil)))) (by decide +kernel)
private theorem p6079945019 : Nat.Prime 6079945019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (434281787, 1)]) (.cons p2 (.cons p7 (.cons p434281787 .nil))) (by decide +kernel)
private theorem row19492 : Covered 19492 19493 :=
  one (certified_pair (j:=19492) (d:=345) p6079944329 p6079945019 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p6080567813 : Nat.Prime 6080567813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (503, 1), (6701, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p503 (.cons p6701 .nil))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p97367 : Nat.Prime 97367 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (547, 1)]) (.cons p2 (.cons p89 (.cons p547 .nil))) (by decide +kernel)
private theorem p6080569151 : Nat.Prime 6080569151 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 2), (1249, 1), (97367, 1)]) (.cons p2 (.cons p5 (.cons p1249 (.cons p97367 .nil)))) (by decide +kernel)
private theorem row19493 : Covered 19493 19494 :=
  one (certified_pair (j:=19493) (d:=669) p6080567813 p6080569151 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p13441 : Nat.Prime 13441 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6081192277 : Nat.Prime 6081192277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1019, 1), (13441, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1019 (.cons p13441 .nil))))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p13063 : Nat.Prime 13063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p59619533 : Nat.Prime 59619533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (163, 1), (13063, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p13063 .nil)))) (by decide +kernel)
private theorem p6081192367 : Nat.Prime 6081192367 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (59619533, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59619533 .nil)))) (by decide +kernel)
private theorem row19494 : Covered 19494 19495 :=
  one (certified_pair (j:=19494) (d:=45) p6081192277 p6081192367 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p7489919 : Nat.Prime 7489919 :=
  certified_prime (a:=13) (f:=[(2, 1), (431, 1), (8689, 1)]) (.cons p2 (.cons p431 (.cons p8689 .nil))) (by decide +kernel)
private theorem p6081814229 : Nat.Prime 6081814229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (7489919, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p7489919 .nil)))) (by decide +kernel)
private theorem p4413511 : Nat.Prime 4413511 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p6081818159 : Nat.Prime 6081818159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (53, 1), (4413511, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p4413511 .nil)))) (by decide +kernel)
private theorem row19495 : Covered 19495 19496 :=
  one (certified_pair (j:=19495) (d:=1965) p6081814229 p6081818159 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p28723 : Nat.Prime 28723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4787, 1)]) (.cons p2 (.cons p3 (.cons p4787 .nil))) (by decide +kernel)
private theorem p6082439927 : Nat.Prime 6082439927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (113, 1), (937, 1), (28723, 1)]) (.cons p2 (.cons p113 (.cons p937 (.cons p28723 .nil)))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p31069 : Nat.Prime 31069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p6082440269 : Nat.Prime 6082440269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (2879, 1), (31069, 1)]) (.cons p2 (.cons p17 (.cons p2879 (.cons p31069 .nil)))) (by decide +kernel)
private theorem row19496 : Covered 19496 19497 :=
  one (certified_pair (j:=19496) (d:=171) p6082439927 p6082440269 (by decide +kernel))
private theorem p8951 : Nat.Prime 8951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p56633 : Nat.Prime 56633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p6083063797 : Nat.Prime 6083063797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (8951, 1), (56633, 1)]) (.cons p2 (.cons p3 (.cons p8951 (.cons p56633 .nil)))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p6083064271 : Nat.Prime 6083064271 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (1493, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1493 (.cons p2663 .nil)))))) (by decide +kernel)
private theorem row19497 : Covered 19497 19498 :=
  one (certified_pair (j:=19497) (d:=237) p6083063797 p6083064271 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p9341 : Nat.Prime 9341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p467 .nil))) (by decide +kernel)
private theorem p74729 : Nat.Prime 74729 :=
  certified_prime (a:=3) (f:=[(2, 3), (9341, 1)]) (.cons p2 (.cons p9341 .nil)) (by decide +kernel)
private theorem p6083687891 : Nat.Prime 6083687891 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (1163, 1), (74729, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1163 (.cons p74729 .nil))))) (by decide +kernel)
private theorem p49081 : Nat.Prime 49081 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 .nil)))) (by decide +kernel)
private theorem p6083688113 : Nat.Prime 6083688113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (61, 1), (127, 1), (49081, 1)]) (.cons p2 (.cons p61 (.cons p127 (.cons p49081 .nil)))) (by decide +kernel)
private theorem row19498 : Covered 19498 19499 :=
  one (certified_pair (j:=19498) (d:=111) p6083687891 p6083688113 (by decide +kernel))
private theorem p418799 : Nat.Prime 418799 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (103, 1), (107, 1)]) (.cons p2 (.cons p19 (.cons p103 (.cons p107 .nil)))) (by decide +kernel)
private theorem p6084311873 : Nat.Prime 6084311873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (227, 1), (418799, 1)]) (.cons p2 (.cons p227 (.cons p418799 .nil))) (by decide +kernel)
private theorem p145349 : Nat.Prime 145349 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem p2034887 : Nat.Prime 2034887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (145349, 1)]) (.cons p2 (.cons p7 (.cons p145349 .nil))) (by decide +kernel)
private theorem p6084312131 : Nat.Prime 6084312131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (2034887, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p2034887 .nil))))) (by decide +kernel)
private theorem row19499 : Covered 19499 19500 :=
  one (certified_pair (j:=19499) (d:=129) p6084311873 p6084312131 (by decide +kernel))
private theorem p25457 : Nat.Prime 25457 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (43, 1)]) (.cons p2 (.cons p37 (.cons p43 .nil))) (by decide +kernel)
private theorem p6084935797 : Nat.Prime 6084935797 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (19919, 1), (25457, 1)]) (.cons p2 (.cons p3 (.cons p19919 (.cons p25457 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p59621 : Nat.Prime 59621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p271 .nil)))) (by decide +kernel)
private theorem p357727 : Nat.Prime 357727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59621, 1)]) (.cons p2 (.cons p3 (.cons p59621 .nil))) (by decide +kernel)
private theorem p6084936271 : Nat.Prime 6084936271 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (7, 1), (357727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p357727 .nil))))) (by decide +kernel)
private theorem row19500 : Covered 19500 19501 :=
  one (certified_pair (j:=19500) (d:=237) p6084935797 p6084936271 (by decide +kernel))
private theorem p19417 : Nat.Prime 19417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p156707 : Nat.Prime 156707 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (419, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p419 .nil)))) (by decide +kernel)
private theorem p6085559639 : Nat.Prime 6085559639 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (19417, 1), (156707, 1)]) (.cons p2 (.cons p19417 (.cons p156707 .nil))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p15559 : Nat.Prime 15559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p2593 .nil))) (by decide +kernel)
private theorem p1521390139 : Nat.Prime 1521390139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (379, 1), (15559, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p379 (.cons p15559 .nil))))) (by decide +kernel)
private theorem p6085560557 : Nat.Prime 6085560557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1521390139, 1)]) (.cons p2 (.cons p1521390139 .nil)) (by decide +kernel)
private theorem row19501 : Covered 19501 19502 :=
  one (certified_pair (j:=19501) (d:=459) p6085559639 p6085560557 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p13679 : Nat.Prime 13679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p437729 : Nat.Prime 437729 :=
  certified_prime (a:=3) (f:=[(2, 5), (13679, 1)]) (.cons p2 (.cons p13679 .nil)) (by decide +kernel)
private theorem p6086184017 : Nat.Prime 6086184017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (79, 1), (437729, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p437729 .nil)))) (by decide +kernel)
private theorem p485729 : Nat.Prime 485729 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (353, 1)]) (.cons p2 (.cons p43 (.cons p353 .nil))) (by decide +kernel)
private theorem p6086184371 : Nat.Prime 6086184371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (179, 1), (485729, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p179 (.cons p485729 .nil))))) (by decide +kernel)
private theorem row19502 : Covered 19502 19503 :=
  one (certified_pair (j:=19502) (d:=177) p6086184017 p6086184371 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p25913 : Nat.Prime 25913 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (79, 1)]) (.cons p2 (.cons p41 (.cons p79 .nil))) (by decide +kernel)
private theorem p6086808223 : Nat.Prime 6086808223 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (3559, 1), (25913, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3559 (.cons p25913 .nil))))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p6086808421 : Nat.Prime 6086808421 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (11, 1), (107, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p107 (.cons p1759 .nil))))))) (by decide +kernel)
private theorem row19503 : Covered 19503 19504 :=
  one (certified_pair (j:=19503) (d:=99) p6086808223 p6086808421 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p19501 : Nat.Prime 19501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6087432161 : Nat.Prime 6087432161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (1951, 1), (19501, 1)]) (.cons p2 (.cons p5 (.cons p1951 (.cons p19501 .nil)))) (by decide +kernel)
private theorem p187721 : Nat.Prime 187721 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (13, 1), (19, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p375443 : Nat.Prime 375443 :=
  certified_prime (a:=2) (f:=[(2, 1), (187721, 1)]) (.cons p2 (.cons p187721 .nil)) (by decide +kernel)
private theorem p6087432803 : Nat.Prime 6087432803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 2), (67, 1), (375443, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p375443 .nil)))) (by decide +kernel)
private theorem row19504 : Covered 19504 19505 :=
  one (certified_pair (j:=19504) (d:=321) p6087432161 p6087432803 (by decide +kernel))
private theorem p55823 : Nat.Prime 55823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p113 .nil)))) (by decide +kernel)
private theorem p160212011 : Nat.Prime 160212011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (55823, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p55823 .nil))))) (by decide +kernel)
private theorem p6088056419 : Nat.Prime 6088056419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (160212011, 1)]) (.cons p2 (.cons p19 (.cons p160212011 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p148171 : Nat.Prime 148171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p449 .nil))))) (by decide +kernel)
private theorem p889027 : Nat.Prime 889027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (148171, 1)]) (.cons p2 (.cons p3 (.cons p148171 .nil))) (by decide +kernel)
private theorem p190251779 : Nat.Prime 190251779 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (889027, 1)]) (.cons p2 (.cons p107 (.cons p889027 .nil))) (by decide +kernel)
private theorem p6088056929 : Nat.Prime 6088056929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (190251779, 1)]) (.cons p2 (.cons p190251779 .nil)) (by decide +kernel)
private theorem row19505 : Covered 19505 19506 :=
  one (certified_pair (j:=19505) (d:=255) p6088056419 p6088056929 (by decide +kernel))
private theorem p85621 : Nat.Prime 85621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1427 .nil)))) (by decide +kernel)
private theorem p6088680553 : Nat.Prime 6088680553 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (2963, 1), (85621, 1)]) (.cons p2 (.cons p3 (.cons p2963 (.cons p85621 .nil)))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p48322867 : Nat.Prime 48322867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1783, 1), (4517, 1)]) (.cons p2 (.cons p3 (.cons p1783 (.cons p4517 .nil)))) (by decide +kernel)
private theorem p6088681243 : Nat.Prime 6088681243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (48322867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p48322867 .nil)))) (by decide +kernel)
private theorem row19506 : Covered 19506 19507 :=
  one (certified_pair (j:=19506) (d:=345) p6088680553 p6088681243 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p80122423 : Nat.Prime 80122423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2521, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p2521 (.cons p5297 .nil)))) (by decide +kernel)
private theorem p6089304149 : Nat.Prime 6089304149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (80122423, 1)]) (.cons p2 (.cons p19 (.cons p80122423 .nil))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p14177 : Nat.Prime 14177 :=
  certified_prime (a:=3) (f:=[(2, 5), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p8364431 : Nat.Prime 8364431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (59, 1), (14177, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p14177 .nil)))) (by decide +kernel)
private theorem p16728863 : Nat.Prime 16728863 :=
  certified_prime (a:=5) (f:=[(2, 1), (8364431, 1)]) (.cons p2 (.cons p8364431 .nil)) (by decide +kernel)
private theorem p234204083 : Nat.Prime 234204083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (16728863, 1)]) (.cons p2 (.cons p7 (.cons p16728863 .nil))) (by decide +kernel)
private theorem p6089306159 : Nat.Prime 6089306159 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (13, 1), (234204083, 1)]) (.cons p2 (.cons p13 (.cons p234204083 .nil))) (by decide +kernel)
private theorem row19507 : Covered 19507 19508 :=
  one (certified_pair (j:=19507) (d:=1005) p6089304149 p6089306159 (by decide +kernel))
private theorem p152393 : Nat.Prime 152393 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (443, 1)]) (.cons p2 (.cons p43 (.cons p443 .nil))) (by decide +kernel)
private theorem p6089929067 : Nat.Prime 6089929067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (53, 1), (152393, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p53 (.cons p152393 .nil))))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p98377 : Nat.Prime 98377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4099, 1)]) (.cons p2 (.cons p3 (.cons p4099 .nil))) (by decide +kernel)
private theorem p761241227 : Nat.Prime 761241227 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (73, 1), (98377, 1)]) (.cons p2 (.cons p53 (.cons p73 (.cons p98377 .nil)))) (by decide +kernel)
private theorem p6089929817 : Nat.Prime 6089929817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (761241227, 1)]) (.cons p2 (.cons p761241227 .nil)) (by decide +kernel)
private theorem row19508 : Covered 19508 19509 :=
  one (certified_pair (j:=19508) (d:=375) p6089929067 p6089929817 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p6090553753 : Nat.Prime 6090553753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (157, 1), (433, 1), (3733, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p433 (.cons p3733 .nil))))) (by decide +kernel)
private theorem p12799 : Nat.Prime 12799 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 4), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p281579 : Nat.Prime 281579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (12799, 1)]) (.cons p2 (.cons p11 (.cons p12799 .nil))) (by decide +kernel)
private theorem p6090553771 : Nat.Prime 6090553771 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (103, 1), (281579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 (.cons p281579 .nil)))))) (by decide +kernel)
private theorem row19509 : Covered 19509 19510 :=
  one (certified_pair (j:=19509) (d:=9) p6090553753 p6090553771 (by decide +kernel))
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p29077 : Nat.Prime 29077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p2423 .nil))) (by decide +kernel)
private theorem p523387 : Nat.Prime 523387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29077, 1)]) (.cons p2 (.cons p3 (.cons p29077 .nil))) (by decide +kernel)
private theorem p6091177907 : Nat.Prime 6091177907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (23, 2), (523387, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p523387 .nil)))) (by decide +kernel)
private theorem p13457 : Nat.Prime 13457 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 2)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p3310423 : Nat.Prime 3310423 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (41, 1), (13457, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p13457 .nil)))) (by decide +kernel)
private theorem p6091178321 : Nat.Prime 6091178321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (3310423, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p3310423 .nil)))) (by decide +kernel)
private theorem row19510 : Covered 19510 19511 :=
  one (certified_pair (j:=19510) (d:=207) p6091177907 p6091178321 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p6091802429 : Nat.Prime 6091802429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (113, 1), (1823, 1), (7393, 1)]) (.cons p2 (.cons p113 (.cons p1823 (.cons p7393 .nil)))) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p608207 : Nat.Prime 608207 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (8219, 1)]) (.cons p2 (.cons p37 (.cons p8219 .nil))) (by decide +kernel)
private theorem p4865657 : Nat.Prime 4865657 :=
  certified_prime (a:=3) (f:=[(2, 3), (608207, 1)]) (.cons p2 (.cons p608207 .nil)) (by decide +kernel)
private theorem p3045901283 : Nat.Prime 3045901283 :=
  certified_prime (a:=2) (f:=[(2, 1), (313, 1), (4865657, 1)]) (.cons p2 (.cons p313 (.cons p4865657 .nil))) (by decide +kernel)
private theorem p6091802567 : Nat.Prime 6091802567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3045901283, 1)]) (.cons p2 (.cons p3045901283 .nil)) (by decide +kernel)
private theorem row19511 : Covered 19511 19512 :=
  one (certified_pair (j:=19511) (d:=69) p6091802429 p6091802567 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p145057769 : Nat.Prime 145057769 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (733, 1), (853, 1)]) (.cons p2 (.cons p29 (.cons p733 (.cons p853 .nil)))) (by decide +kernel)
private theorem p6092426299 : Nat.Prime 6092426299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (145057769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p145057769 .nil)))) (by decide +kernel)
private theorem p15731 : Nat.Prime 15731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6092427529 : Nat.Prime 6092427529 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 3), (11, 1), (163, 1), (15731, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 (.cons p15731 .nil))))) (by decide +kernel)
private theorem row19512 : Covered 19512 19513 :=
  one (certified_pair (j:=19512) (d:=615) p6092426299 p6092427529 (by decide +kernel))
private theorem p41887 : Nat.Prime 41887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p14576677 : Nat.Prime 14576677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (41887, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41887 .nil)))) (by decide +kernel)
private theorem p6093050987 : Nat.Prime 6093050987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (14576677, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p14576677 .nil)))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p6093051737 : Nat.Prime 6093051737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 2), (31, 1), (151, 1), (563, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p151 (.cons p563 .nil))))) (by decide +kernel)
private theorem row19513 : Covered 19513 19514 :=
  one (certified_pair (j:=19513) (d:=375) p6093050987 p6093051737 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p17159 : Nat.Prime 17159 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p373 .nil))) (by decide +kernel)
private theorem p6093675671 : Nat.Prime 6093675671 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (2089, 1), (17159, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2089 (.cons p17159 .nil))))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p16061 : Nat.Prime 16061 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1477613 : Nat.Prime 1477613 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (16061, 1)]) (.cons p2 (.cons p23 (.cons p16061 .nil))) (by decide +kernel)
private theorem p6093676013 : Nat.Prime 6093676013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1031, 1), (1477613, 1)]) (.cons p2 (.cons p1031 (.cons p1477613 .nil))) (by decide +kernel)
private theorem row19514 : Covered 19514 19515 :=
  one (certified_pair (j:=19514) (d:=171) p6093675671 p6093676013 (by decide +kernel))
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p24917 : Nat.Prime 24917 :=
  certified_prime (a:=2) (f:=[(2, 2), (6229, 1)]) (.cons p2 (.cons p6229 .nil)) (by decide +kernel)
private theorem p23621317 : Nat.Prime 23621317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (24917, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p24917 .nil)))) (by decide +kernel)
private theorem p6094299787 : Nat.Prime 6094299787 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (23621317, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p23621317 .nil)))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p140681 : Nat.Prime 140681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3517, 1)]) (.cons p2 (.cons p5 (.cons p3517 .nil))) (by decide +kernel)
private theorem p6094300921 : Nat.Prime 6094300921 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (19, 2), (140681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p140681 .nil))))) (by decide +kernel)
private theorem row19515 : Covered 19515 19516 :=
  one (certified_pair (j:=19515) (d:=567) p6094299787 p6094300921 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p761865527 : Nat.Prime 761865527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (997, 1), (9319, 1)]) (.cons p2 (.cons p41 (.cons p997 (.cons p9319 .nil)))) (by decide +kernel)
private theorem p6094924217 : Nat.Prime 6094924217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (761865527, 1)]) (.cons p2 (.cons p761865527 .nil)) (by decide +kernel)
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p25608931 : Nat.Prime 25608931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (163, 1), (5237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p5237 .nil))))) (by decide +kernel)
private theorem p6094925579 : Nat.Prime 6094925579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (25608931, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p25608931 .nil)))) (by decide +kernel)
private theorem row19516 : Covered 19516 19517 :=
  one (certified_pair (j:=19516) (d:=681) p6094924217 p6094925579 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p6095549321 : Nat.Prime 6095549321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (2473, 1), (8803, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2473 (.cons p8803 .nil))))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p2580673 : Nat.Prime 2580673 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13441, 1)]) (.cons p2 (.cons p3 (.cons p13441 .nil))) (by decide +kernel)
private theorem p6095549627 : Nat.Prime 6095549627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1181, 1), (2580673, 1)]) (.cons p2 (.cons p1181 (.cons p2580673 .nil))) (by decide +kernel)
private theorem row19517 : Covered 19517 19518 :=
  one (certified_pair (j:=19517) (d:=153) p6095549321 p6095549627 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p25933 : Nat.Prime 25933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p6096174043 : Nat.Prime 6096174043 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (193, 1), (25933, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p193 (.cons p25933 .nil)))))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p93557 : Nat.Prime 93557 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1231, 1)]) (.cons p2 (.cons p19 (.cons p1231 .nil))) (by decide +kernel)
private theorem p6096174121 : Nat.Prime 6096174121 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (181, 1), (93557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p93557 .nil))))) (by decide +kernel)
private theorem row19518 : Covered 19518 19519 :=
  one (certified_pair (j:=19518) (d:=39) p6096174043 p6096174121 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p42073 : Nat.Prime 42073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p1753 .nil))) (by decide +kernel)
private theorem p6096798431 : Nat.Prime 6096798431 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (337, 1), (42073, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p337 (.cons p42073 .nil))))) (by decide +kernel)
private theorem p11207351 : Nat.Prime 11207351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p41 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p89658809 : Nat.Prime 89658809 :=
  certified_prime (a:=3) (f:=[(2, 3), (11207351, 1)]) (.cons p2 (.cons p11207351 .nil)) (by decide +kernel)
private theorem p6096799013 : Nat.Prime 6096799013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (89658809, 1)]) (.cons p2 (.cons p17 (.cons p89658809 .nil))) (by decide +kernel)
private theorem row19519 : Covered 19519 19520 :=
  one (certified_pair (j:=19519) (d:=291) p6096798431 p6096799013 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p1762261 : Nat.Prime 1762261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1277 .nil))))) (by decide +kernel)
private theorem p6097423061 : Nat.Prime 6097423061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (173, 1), (1762261, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p1762261 .nil)))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p442291 : Nat.Prime 442291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p641 .nil))))) (by decide +kernel)
private theorem p6097423727 : Nat.Prime 6097423727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (113, 1), (442291, 1)]) (.cons p2 (.cons p61 (.cons p113 (.cons p442291 .nil)))) (by decide +kernel)
private theorem row19520 : Covered 19520 19521 :=
  one (certified_pair (j:=19520) (d:=333) p6097423061 p6097423727 (by decide +kernel))
private theorem p156577 : Nat.Prime 156577 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p6098047843 : Nat.Prime 6098047843 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (6491, 1), (156577, 1)]) (.cons p2 (.cons p3 (.cons p6491 (.cons p156577 .nil)))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p1924889 : Nat.Prime 1924889 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (37, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p929 .nil)))) (by decide +kernel)
private theorem p6098048353 : Nat.Prime 6098048353 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 2), (11, 1), (1924889, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1924889 .nil)))) (by decide +kernel)
private theorem row19521 : Covered 19521 19522 :=
  one (certified_pair (j:=19521) (d:=255) p6098047843 p6098048353 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p108904871 : Nat.Prime 108904871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2411, 1), (4517, 1)]) (.cons p2 (.cons p5 (.cons p2411 (.cons p4517 .nil)))) (by decide +kernel)
private theorem p217809743 : Nat.Prime 217809743 :=
  certified_prime (a:=5) (f:=[(2, 1), (108904871, 1)]) (.cons p2 (.cons p108904871 .nil)) (by decide +kernel)
private theorem p3049336403 : Nat.Prime 3049336403 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (217809743, 1)]) (.cons p2 (.cons p7 (.cons p217809743 .nil))) (by decide +kernel)
private theorem p6098672807 : Nat.Prime 6098672807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3049336403, 1)]) (.cons p2 (.cons p3049336403 .nil)) (by decide +kernel)
private theorem p43561949 : Nat.Prime 43561949 :=
  certified_prime (a:=2) (f:=[(2, 2), (2411, 1), (4517, 1)]) (.cons p2 (.cons p2411 (.cons p4517 .nil))) (by decide +kernel)
private theorem p6098672861 : Nat.Prime 6098672861 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (43561949, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43561949 .nil)))) (by decide +kernel)
private theorem row19522 : Covered 19522 19523 :=
  one (certified_pair (j:=19522) (d:=27) p6098672807 p6098672861 (by decide +kernel))
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4121147 : Nat.Prime 4121147 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1), (7333, 1)]) (.cons p2 (.cons p281 (.cons p7333 .nil))) (by decide +kernel)
private theorem p3049648781 : Nat.Prime 3049648781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (4121147, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p4121147 .nil)))) (by decide +kernel)
private theorem p6099297563 : Nat.Prime 6099297563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3049648781, 1)]) (.cons p2 (.cons p3049648781 .nil)) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p152482441 : Nat.Prime 152482441 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (71, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 (.cons p1627 .nil)))))) (by decide +kernel)
private theorem p6099297641 : Nat.Prime 6099297641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (152482441, 1)]) (.cons p2 (.cons p5 (.cons p152482441 .nil))) (by decide +kernel)
private theorem row19523 : Covered 19523 19524 :=
  one (certified_pair (j:=19523) (d:=39) p6099297563 p6099297641 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p19551031 : Nat.Prime 19551031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (233, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 (.cons p2797 .nil))))) (by decide +kernel)
private theorem p6099921673 : Nat.Prime 6099921673 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (19551031, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19551031 .nil)))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p29047253 : Nat.Prime 29047253 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (149, 1), (163, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p149 (.cons p163 .nil))))) (by decide +kernel)
private theorem p6099923131 : Nat.Prime 6099923131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29047253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29047253 .nil))))) (by decide +kernel)
private theorem row19524 : Covered 19524 19525 :=
  one (certified_pair (j:=19524) (d:=729) p6099921673 p6099923131 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6100546757 : Nat.Prime 6100546757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (823, 1), (1201, 1), (1543, 1)]) (.cons p2 (.cons p823 (.cons p1201 (.cons p1543 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p1924463 : Nat.Prime 1924463 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (59, 1), (347, 1)]) (.cons p2 (.cons p47 (.cons p59 (.cons p347 .nil)))) (by decide +kernel)
private theorem p6100547711 : Nat.Prime 6100547711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (317, 1), (1924463, 1)]) (.cons p2 (.cons p5 (.cons p317 (.cons p1924463 .nil)))) (by decide +kernel)
private theorem row19525 : Covered 19525 19526 :=
  one (certified_pair (j:=19525) (d:=477) p6100546757 p6100547711 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p247031 : Nat.Prime 247031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (3529, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3529 .nil)))) (by decide +kernel)
private theorem p6101171639 : Nat.Prime 6101171639 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (53, 1), (233, 1), (247031, 1)]) (.cons p2 (.cons p53 (.cons p233 (.cons p247031 .nil)))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p22541 : Nat.Prime 22541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p45083 : Nat.Prime 45083 :=
  certified_prime (a:=2) (f:=[(2, 1), (22541, 1)]) (.cons p2 (.cons p22541 .nil)) (by decide +kernel)
private theorem p6101172557 : Nat.Prime 6101172557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (1471, 1), (45083, 1)]) (.cons p2 (.cons p23 (.cons p1471 (.cons p45083 .nil)))) (by decide +kernel)
private theorem row19526 : Covered 19526 19527 :=
  one (certified_pair (j:=19526) (d:=459) p6101171639 p6101172557 (by decide +kernel))
private theorem p8887 : Nat.Prime 8887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p6101796427 : Nat.Prime 6101796427 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (101, 1), (103, 1), (8887, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p101 (.cons p103 (.cons p8887 .nil)))))) (by decide +kernel)
private theorem p56941 : Nat.Prime 56941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p73 .nil))))) (by decide +kernel)
private theorem p6101797561 : Nat.Prime 6101797561 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (47, 1), (56941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 (.cons p56941 .nil)))))) (by decide +kernel)
private theorem row19527 : Covered 19527 19528 :=
  one (certified_pair (j:=19527) (d:=567) p6101796427 p6101797561 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p6102421901 : Nat.Prime 6102421901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (859, 1), (3739, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p859 (.cons p3739 .nil))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p51827 : Nat.Prime 51827 :=
  certified_prime (a:=2) (f:=[(2, 1), (25913, 1)]) (.cons p2 (.cons p25913 .nil)) (by decide +kernel)
private theorem p6102421943 : Nat.Prime 6102421943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (113, 1), (521, 1), (51827, 1)]) (.cons p2 (.cons p113 (.cons p521 (.cons p51827 .nil)))) (by decide +kernel)
private theorem row19528 : Covered 19528 19529 :=
  one (certified_pair (j:=19528) (d:=21) p6102421901 p6102421943 (by decide +kernel))
private theorem p1227977 : Nat.Prime 1227977 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (67, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6103045691 : Nat.Prime 6103045691 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (71, 1), (1227977, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p1227977 .nil))))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p115781 : Nat.Prime 115781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p827 .nil)))) (by decide +kernel)
private theorem p6103048073 : Nat.Prime 6103048073 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (11, 1), (599, 1), (115781, 1)]) (.cons p2 (.cons p11 (.cons p599 (.cons p115781 .nil)))) (by decide +kernel)
private theorem row19529 : Covered 19529 19530 :=
  one (certified_pair (j:=19529) (d:=1191) p6103045691 p6103048073 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p6103671841 : Nat.Prime 6103671841 :=
  certified_prime_with_fuel (fuel:=33) (a:=39) (f:=[(2, 5), (3, 3), (5, 1), (7, 1), (17, 1), (31, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p31 (.cons p383 .nil))))))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p199193 : Nat.Prime 199193 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (3557, 1)]) (.cons p2 (.cons p7 (.cons p3557 .nil))) (by decide +kernel)
private theorem p6103671907 : Nat.Prime 6103671907 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 1), (5107, 1), (199193, 1)]) (.cons p2 (.cons p3 (.cons p5107 (.cons p199193 .nil)))) (by decide +kernel)
private theorem row19530 : Covered 19530 19531 :=
  one (certified_pair (j:=19530) (d:=33) p6103671841 p6103671907 (by decide +kernel))
private theorem p9420211 : Nat.Prime 9420211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (47, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p1526074183 : Nat.Prime 1526074183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (9420211, 1)]) (.cons p2 (.cons p3 (.cons p9420211 .nil))) (by decide +kernel)
private theorem p6104296733 : Nat.Prime 6104296733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1526074183, 1)]) (.cons p2 (.cons p1526074183 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p53569 : Nat.Prime 53569 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2571313 : Nat.Prime 2571313 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (53569, 1)]) (.cons p2 (.cons p3 (.cons p53569 .nil))) (by decide +kernel)
private theorem p6104297063 : Nat.Prime 6104297063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1187, 1), (2571313, 1)]) (.cons p2 (.cons p1187 (.cons p2571313 .nil))) (by decide +kernel)
private theorem row19531 : Covered 19531 19532 :=
  one (certified_pair (j:=19531) (d:=165) p6104296733 p6104297063 (by decide +kernel))
private theorem p4210291 : Nat.Prime 4210291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p6104921951 : Nat.Prime 6104921951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (29, 1), (4210291, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4210291 .nil)))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6104921957 : Nat.Prime 6104921957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (5581, 2)]) (.cons p2 (.cons p7 (.cons p5581 .nil))) (by decide +kernel)
private theorem row19532 : Covered 19532 19533 :=
  one (certified_pair (j:=19532) (d:=3) p6104921951 p6104921957 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p12269 : Nat.Prime 12269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3067, 1)]) (.cons p2 (.cons p3067 .nil)) (by decide +kernel)
private theorem p3558011 : Nat.Prime 3558011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (12269, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p12269 .nil)))) (by decide +kernel)
private theorem p6105546877 : Nat.Prime 6105546877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (3558011, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p3558011 .nil))))) (by decide +kernel)
private theorem p6105547207 : Nat.Prime 6105547207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (89, 1), (137, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p137 (.cons p281 .nil)))))) (by decide +kernel)
private theorem row19533 : Covered 19533 19534 :=
  one (certified_pair (j:=19533) (d:=165) p6105546877 p6105547207 (by decide +kernel))
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p43613 : Nat.Prime 43613 :=
  certified_prime (a:=2) (f:=[(2, 2), (10903, 1)]) (.cons p2 (.cons p10903 .nil)) (by decide +kernel)
private theorem p3227363 : Nat.Prime 3227363 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (43613, 1)]) (.cons p2 (.cons p37 (.cons p43613 .nil))) (by decide +kernel)
private theorem p6106170797 : Nat.Prime 6106170797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (3227363, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p3227363 .nil)))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p26777 : Nat.Prime 26777 :=
  certified_prime (a:=3) (f:=[(2, 3), (3347, 1)]) (.cons p2 (.cons p3347 .nil)) (by decide +kernel)
private theorem p6106173527 : Nat.Prime 6106173527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (353, 1), (26777, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p353 (.cons p26777 .nil))))) (by decide +kernel)
private theorem row19534 : Covered 19534 19535 :=
  one (certified_pair (j:=19534) (d:=1365) p6106170797 p6106173527 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p27277 : Nat.Prime 27277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p2273 .nil))) (by decide +kernel)
private theorem p272771 : Nat.Prime 272771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (27277, 1)]) (.cons p2 (.cons p5 (.cons p27277 .nil))) (by decide +kernel)
private theorem p6106797149 : Nat.Prime 6106797149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (193, 1), (272771, 1)]) (.cons p2 (.cons p29 (.cons p193 (.cons p272771 .nil)))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p13523 : Nat.Prime 13523 :=
  certified_prime (a:=2) (f:=[(2, 1), (6761, 1)]) (.cons p2 (.cons p6761 .nil)) (by decide +kernel)
private theorem p6106797479 : Nat.Prime 6106797479 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (43, 1), (59, 1), (89, 1), (13523, 1)]) (.cons p2 (.cons p43 (.cons p59 (.cons p89 (.cons p13523 .nil))))) (by decide +kernel)
private theorem row19535 : Covered 19535 19536 :=
  one (certified_pair (j:=19535) (d:=165) p6106797149 p6106797479 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p6107422267 : Nat.Prime 6107422267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (4783, 1), (6449, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4783 (.cons p6449 .nil))))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1051553 : Nat.Prime 1051553 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (1933, 1)]) (.cons p2 (.cons p17 (.cons p1933 .nil))) (by decide +kernel)
private theorem p2103107 : Nat.Prime 2103107 :=
  certified_prime (a:=2) (f:=[(2, 1), (1051553, 1)]) (.cons p2 (.cons p1051553 .nil)) (by decide +kernel)
private theorem p6107422729 : Nat.Prime 6107422729 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 3), (3, 1), (11, 2), (2103107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2103107 .nil)))) (by decide +kernel)
private theorem row19536 : Covered 19536 19537 :=
  one (certified_pair (j:=19536) (d:=231) p6107422267 p6107422729 (by decide +kernel))
private theorem p82559 : Nat.Prime 82559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (5897, 1)]) (.cons p2 (.cons p7 (.cons p5897 .nil))) (by decide +kernel)
private theorem p2641889 : Nat.Prime 2641889 :=
  certified_prime (a:=3) (f:=[(2, 5), (82559, 1)]) (.cons p2 (.cons p82559 .nil)) (by decide +kernel)
private theorem p6108047369 : Nat.Prime 6108047369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 2), (2641889, 1)]) (.cons p2 (.cons p17 (.cons p2641889 .nil))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p42719 : Nat.Prime 42719 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6108048059 : Nat.Prime 6108048059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (1459, 1), (42719, 1)]) (.cons p2 (.cons p7 (.cons p1459 (.cons p42719 .nil)))) (by decide +kernel)
private theorem row19537 : Covered 19537 19538 :=
  one (certified_pair (j:=19537) (d:=345) p6108047369 p6108048059 (by decide +kernel))
private theorem p21961 : Nat.Prime 21961 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10014217 : Nat.Prime 10014217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (21961, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p21961 .nil)))) (by decide +kernel)
private theorem p6108672371 : Nat.Prime 6108672371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (10014217, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p10014217 .nil)))) (by decide +kernel)
private theorem p3936001 : Nat.Prime 3936001 :=
  certified_prime (a:=14) (f:=[(2, 8), (3, 1), (5, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6108673553 : Nat.Prime 6108673553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (97, 1), (3936001, 1)]) (.cons p2 (.cons p97 (.cons p3936001 .nil))) (by decide +kernel)
private theorem row19538 : Covered 19538 19539 :=
  one (certified_pair (j:=19538) (d:=591) p6108672371 p6108673553 (by decide +kernel))
private theorem p3827881 : Nat.Prime 3827881 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p6109298077 : Nat.Prime 6109298077 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (3827881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p3827881 .nil))))) (by decide +kernel)
private theorem p19319 : Nat.Prime 19319 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (743, 1)]) (.cons p2 (.cons p13 (.cons p743 .nil))) (by decide +kernel)
private theorem p38639 : Nat.Prime 38639 :=
  certified_prime (a:=29) (f:=[(2, 1), (19319, 1)]) (.cons p2 (.cons p19319 .nil)) (by decide +kernel)
private theorem p695503 : Nat.Prime 695503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (38639, 1)]) (.cons p2 (.cons p3 (.cons p38639 .nil))) (by decide +kernel)
private theorem p169702733 : Nat.Prime 169702733 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (695503, 1)]) (.cons p2 (.cons p61 (.cons p695503 .nil))) (by decide +kernel)
private theorem p339405467 : Nat.Prime 339405467 :=
  certified_prime (a:=2) (f:=[(2, 1), (169702733, 1)]) (.cons p2 (.cons p169702733 .nil)) (by decide +kernel)
private theorem p6109298407 : Nat.Prime 6109298407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (339405467, 1)]) (.cons p2 (.cons p3 (.cons p339405467 .nil))) (by decide +kernel)
private theorem row19539 : Covered 19539 19540 :=
  one (certified_pair (j:=19539) (d:=165) p6109298077 p6109298407 (by decide +kernel))
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p277723783 : Nat.Prime 277723783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (149, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p4931 .nil))))) (by decide +kernel)
private theorem p6109923227 : Nat.Prime 6109923227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (277723783, 1)]) (.cons p2 (.cons p11 (.cons p277723783 .nil))) (by decide +kernel)
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p36017 : Nat.Prime 36017 :=
  certified_prime (a:=3) (f:=[(2, 4), (2251, 1)]) (.cons p2 (.cons p2251 .nil)) (by decide +kernel)
private theorem p6109923881 : Nat.Prime 6109923881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (4241, 1), (36017, 1)]) (.cons p2 (.cons p5 (.cons p4241 (.cons p36017 .nil)))) (by decide +kernel)
private theorem row19540 : Covered 19540 19541 :=
  one (certified_pair (j:=19540) (d:=327) p6109923227 p6109923881 (by decide +kernel))
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p247993 : Nat.Prime 247993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (10333, 1)]) (.cons p2 (.cons p3 (.cons p10333 .nil))) (by decide +kernel)
private theorem p5455847 : Nat.Prime 5455847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (247993, 1)]) (.cons p2 (.cons p11 (.cons p247993 .nil))) (by decide +kernel)
private theorem p763818581 : Nat.Prime 763818581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (5455847, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5455847 .nil)))) (by decide +kernel)
private theorem p6110548649 : Nat.Prime 6110548649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (763818581, 1)]) (.cons p2 (.cons p763818581 .nil)) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p98873 : Nat.Prime 98873 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (727, 1)]) (.cons p2 (.cons p17 (.cons p727 .nil))) (by decide +kernel)
private theorem p6110549147 : Nat.Prime 6110549147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (2377, 1), (98873, 1)]) (.cons p2 (.cons p13 (.cons p2377 (.cons p98873 .nil)))) (by decide +kernel)
private theorem row19541 : Covered 19541 19542 :=
  one (certified_pair (j:=19541) (d:=249) p6110548649 p6110549147 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p6111174151 : Nat.Prime 6111174151 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (31, 1), (229, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p229 (.cons p1913 .nil)))))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p47917 : Nat.Prime 47917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 3)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p191669 : Nat.Prime 191669 :=
  certified_prime (a:=2) (f:=[(2, 2), (47917, 1)]) (.cons p2 (.cons p47917 .nil)) (by decide +kernel)
private theorem p6111174397 : Nat.Prime 6111174397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (2657, 1), (191669, 1)]) (.cons p2 (.cons p3 (.cons p2657 (.cons p191669 .nil)))) (by decide +kernel)
private theorem row19542 : Covered 19542 19543 :=
  one (certified_pair (j:=19542) (d:=123) p6111174151 p6111174397 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p123341 : Nat.Prime 123341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (881, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p881 .nil)))) (by decide +kernel)
private theorem p986729 : Nat.Prime 986729 :=
  certified_prime (a:=3) (f:=[(2, 3), (123341, 1)]) (.cons p2 (.cons p123341 .nil)) (by decide +kernel)
private theorem p6111799427 : Nat.Prime 6111799427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (163, 1), (986729, 1)]) (.cons p2 (.cons p19 (.cons p163 (.cons p986729 .nil)))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p188729 : Nat.Prime 188729 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (761, 1)]) (.cons p2 (.cons p31 (.cons p761 .nil))) (by decide +kernel)
private theorem p6111799937 : Nat.Prime 6111799937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (11, 1), (23, 1), (188729, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p188729 .nil)))) (by decide +kernel)
private theorem row19543 : Covered 19543 19544 :=
  one (certified_pair (j:=19543) (d:=255) p6111799427 p6111799937 (by decide +kernel))
private theorem p56731 : Nat.Prime 56731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p3056212433 : Nat.Prime 3056212433 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (13, 1), (37, 1), (56731, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p56731 .nil))))) (by decide +kernel)
private theorem p6112424867 : Nat.Prime 6112424867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3056212433, 1)]) (.cons p2 (.cons p3056212433 .nil)) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p210599 : Nat.Prime 210599 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (3631, 1)]) (.cons p2 (.cons p29 (.cons p3631 .nil))) (by decide +kernel)
private theorem p6112425377 : Nat.Prime 6112425377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (907, 1), (210599, 1)]) (.cons p2 (.cons p907 (.cons p210599 .nil))) (by decide +kernel)
private theorem row19544 : Covered 19544 19545 :=
  one (certified_pair (j:=19544) (d:=255) p6112424867 p6112425377 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p6113050399 : Nat.Prime 6113050399 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (7, 1), (13, 1), (277, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p277 (.cons p499 .nil)))))) (by decide +kernel)
private theorem p584869 : Nat.Prime 584869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p61 .nil))))) (by decide +kernel)
private theorem p6113050789 : Nat.Prime 6113050789 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (67, 1), (584869, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p584869 .nil))))) (by decide +kernel)
private theorem row19545 : Covered 19545 19546 :=
  one (certified_pair (j:=19545) (d:=195) p6113050399 p6113050789 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p81281 : Nat.Prime 81281 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p162563 : Nat.Prime 162563 :=
  certified_prime (a:=2) (f:=[(2, 1), (81281, 1)]) (.cons p2 (.cons p81281 .nil)) (by decide +kernel)
private theorem p975379 : Nat.Prime 975379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (162563, 1)]) (.cons p2 (.cons p3 (.cons p162563 .nil))) (by decide +kernel)
private theorem p6113675573 : Nat.Prime 6113675573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1567, 1), (975379, 1)]) (.cons p2 (.cons p1567 (.cons p975379 .nil))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6113676623 : Nat.Prime 6113676623 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (47, 1), (127, 1), (179, 1), (2861, 1)]) (.cons p2 (.cons p47 (.cons p127 (.cons p179 (.cons p2861 .nil))))) (by decide +kernel)
private theorem row19546 : Covered 19546 19547 :=
  one (certified_pair (j:=19546) (d:=525) p6113675573 p6113676623 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p79817 : Nat.Prime 79817 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (907, 1)]) (.cons p2 (.cons p11 (.cons p907 .nil))) (by decide +kernel)
private theorem p6114301469 : Nat.Prime 6114301469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (1741, 1), (79817, 1)]) (.cons p2 (.cons p11 (.cons p1741 (.cons p79817 .nil)))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p3860039 : Nat.Prime 3860039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (127, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p127 (.cons p167 .nil))))) (by decide +kernel)
private theorem p277922809 : Nat.Prime 277922809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (3860039, 1)]) (.cons p2 (.cons p3 (.cons p3860039 .nil))) (by decide +kernel)
private theorem p6114301799 : Nat.Prime 6114301799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (277922809, 1)]) (.cons p2 (.cons p11 (.cons p277922809 .nil))) (by decide +kernel)
private theorem row19547 : Covered 19547 19548 :=
  one (certified_pair (j:=19547) (d:=165) p6114301469 p6114301799 (by decide +kernel))
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p59471 : Nat.Prime 59471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p313 .nil)))) (by decide +kernel)
private theorem p6114927163 : Nat.Prime 6114927163 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17137, 1), (59471, 1)]) (.cons p2 (.cons p3 (.cons p17137 (.cons p59471 .nil)))) (by decide +kernel)
private theorem p585721 : Nat.Prime 585721 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1627 .nil)))) (by decide +kernel)
private theorem p6114927241 : Nat.Prime 6114927241 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (585721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p585721 .nil))))) (by decide +kernel)
private theorem row19548 : Covered 19548 19549 :=
  one (certified_pair (j:=19548) (d:=39) p6114927163 p6114927241 (by decide +kernel))
private theorem p2057723 : Nat.Prime 2057723 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (71, 1), (337, 1)]) (.cons p2 (.cons p43 (.cons p71 (.cons p337 .nil)))) (by decide +kernel)
private theorem p6115552757 : Nat.Prime 6115552757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (743, 1), (2057723, 1)]) (.cons p2 (.cons p743 (.cons p2057723 .nil))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p6115552847 : Nat.Prime 6115552847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (2591, 1), (3947, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p2591 (.cons p3947 .nil))))) (by decide +kernel)
private theorem row19549 : Covered 19549 19550 :=
  one (certified_pair (j:=19549) (d:=45) p6115552757 p6115552847 (by decide +kernel))
private theorem p100927 : Nat.Prime 100927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3027811 : Nat.Prime 3027811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (100927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p100927 .nil)))) (by decide +kernel)
private theorem p6116178221 : Nat.Prime 6116178221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (101, 1), (3027811, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p3027811 .nil)))) (by decide +kernel)
private theorem p534631 : Nat.Prime 534631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (71, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p251 .nil))))) (by decide +kernel)
private theorem p1529044661 : Nat.Prime 1529044661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (534631, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p534631 .nil))))) (by decide +kernel)
private theorem p3058089323 : Nat.Prime 3058089323 :=
  certified_prime (a:=2) (f:=[(2, 1), (1529044661, 1)]) (.cons p2 (.cons p1529044661 .nil)) (by decide +kernel)
private theorem p6116178647 : Nat.Prime 6116178647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3058089323, 1)]) (.cons p2 (.cons p3058089323 .nil)) (by decide +kernel)
private theorem row19550 : Covered 19550 19551 :=
  one (certified_pair (j:=19550) (d:=213) p6116178221 p6116178647 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p6116803993 : Nat.Prime 6116803993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (1093, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1093 (.cons p1993 .nil))))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p22963 : Nat.Prime 22963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p89 .nil)))) (by decide +kernel)
private theorem p505187 : Nat.Prime 505187 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (22963, 1)]) (.cons p2 (.cons p11 (.cons p22963 .nil))) (by decide +kernel)
private theorem p1019467367 : Nat.Prime 1019467367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1009, 1), (505187, 1)]) (.cons p2 (.cons p1009 (.cons p505187 .nil))) (by decide +kernel)
private theorem p6116804203 : Nat.Prime 6116804203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1019467367, 1)]) (.cons p2 (.cons p3 (.cons p1019467367 .nil))) (by decide +kernel)
private theorem row19551 : Covered 19551 19552 :=
  one (certified_pair (j:=19551) (d:=105) p6116803993 p6116804203 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p1377179 : Nat.Prime 1377179 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (1061, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p6117429119 : Nat.Prime 6117429119 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2221, 1), (1377179, 1)]) (.cons p2 (.cons p2221 (.cons p1377179 .nil))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1306027 : Nat.Prime 1306027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6117430469 : Nat.Prime 6117430469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1171, 1), (1306027, 1)]) (.cons p2 (.cons p1171 (.cons p1306027 .nil))) (by decide +kernel)
private theorem row19552 : Covered 19552 19553 :=
  one (certified_pair (j:=19552) (d:=675) p6117429119 p6117430469 (by decide +kernel))
private theorem p23087 : Nat.Prime 23087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 .nil)))) (by decide +kernel)
private theorem p12236111 : Nat.Prime 12236111 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (53, 1), (23087, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p23087 .nil)))) (by decide +kernel)
private theorem p6118055501 : Nat.Prime 6118055501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 3), (12236111, 1)]) (.cons p2 (.cons p5 (.cons p12236111 .nil))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p45737 : Nat.Prime 45737 :=
  certified_prime (a:=3) (f:=[(2, 3), (5717, 1)]) (.cons p2 (.cons p5717 .nil)) (by decide +kernel)
private theorem p66883 : Nat.Prime 66883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p157 .nil)))) (by decide +kernel)
private theorem p6118055543 : Nat.Prime 6118055543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (45737, 1), (66883, 1)]) (.cons p2 (.cons p45737 (.cons p66883 .nil))) (by decide +kernel)
private theorem row19553 : Covered 19553 19554 :=
  one (certified_pair (j:=19553) (d:=21) p6118055501 p6118055543 (by decide +kernel))
private theorem p6118680937 : Nat.Prime 6118680937 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (89, 1), (167, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 (.cons p167 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p10973 : Nat.Prime 10973 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p211 .nil))) (by decide +kernel)
private theorem p65839 : Nat.Prime 65839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10973, 1)]) (.cons p2 (.cons p3 (.cons p10973 .nil))) (by decide +kernel)
private theorem p6118681627 : Nat.Prime 6118681627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (1721, 1), (65839, 1)]) (.cons p2 (.cons p3 (.cons p1721 (.cons p65839 .nil)))) (by decide +kernel)
private theorem row19554 : Covered 19554 19555 :=
  one (certified_pair (j:=19554) (d:=345) p6118680937 p6118681627 (by decide +kernel))
private theorem p593071 : Nat.Prime 593071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p373 .nil))))) (by decide +kernel)
private theorem p6119306579 : Nat.Prime 6119306579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (67, 1), (593071, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 (.cons p593071 .nil))))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18583 : Nat.Prime 18583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p6119307569 : Nat.Prime 6119307569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (1871, 1), (18583, 1)]) (.cons p2 (.cons p11 (.cons p1871 (.cons p18583 .nil)))) (by decide +kernel)
private theorem row19555 : Covered 19555 19556 :=
  one (certified_pair (j:=19555) (d:=495) p6119306579 p6119307569 (by decide +kernel))
private theorem p6967 : Nat.Prime 6967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1072919 : Nat.Prime 1072919 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (6967, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p6967 .nil)))) (by decide +kernel)
private theorem p2145839 : Nat.Prime 2145839 :=
  certified_prime (a:=11) (f:=[(2, 1), (1072919, 1)]) (.cons p2 (.cons p1072919 .nil)) (by decide +kernel)
private theorem p6119932829 : Nat.Prime 6119932829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (31, 1), (2145839, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p2145839 .nil)))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p174367 : Nat.Prime 174367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (3229, 1)]) (.cons p2 (.cons p3 (.cons p3229 .nil))) (by decide +kernel)
private theorem p6119932967 : Nat.Prime 6119932967 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (109, 1), (174367, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p109 (.cons p174367 .nil))))) (by decide +kernel)
private theorem row19556 : Covered 19556 19557 :=
  one (certified_pair (j:=19556) (d:=69) p6119932829 p6119932967 (by decide +kernel))
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p6120558397 : Nat.Prime 6120558397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5573, 1), (10169, 1)]) (.cons p2 (.cons p3 (.cons p5573 (.cons p10169 .nil)))) (by decide +kernel)
private theorem p181997 : Nat.Prime 181997 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (263, 1)]) (.cons p2 (.cons p173 (.cons p263 .nil))) (by decide +kernel)
private theorem p6120559111 : Nat.Prime 6120559111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (59, 1), (181997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p59 (.cons p181997 .nil)))))) (by decide +kernel)
private theorem row19557 : Covered 19557 19558 :=
  one (certified_pair (j:=19557) (d:=357) p6120558397 p6120559111 (by decide +kernel))
private theorem p37003 : Nat.Prime 37003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p881 .nil)))) (by decide +kernel)
private theorem p31230533 : Nat.Prime 31230533 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (37003, 1)]) (.cons p2 (.cons p211 (.cons p37003 .nil))) (by decide +kernel)
private theorem p62461067 : Nat.Prime 62461067 :=
  certified_prime (a:=2) (f:=[(2, 1), (31230533, 1)]) (.cons p2 (.cons p31230533 .nil)) (by decide +kernel)
private theorem p6121184567 : Nat.Prime 6121184567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (62461067, 1)]) (.cons p2 (.cons p7 (.cons p62461067 .nil))) (by decide +kernel)
private theorem p1647251 : Nat.Prime 1647251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p599 .nil)))) (by decide +kernel)
private theorem p6121184717 : Nat.Prime 6121184717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (929, 1), (1647251, 1)]) (.cons p2 (.cons p929 (.cons p1647251 .nil))) (by decide +kernel)
private theorem row19558 : Covered 19558 19559 :=
  one (certified_pair (j:=19558) (d:=75) p6121184567 p6121184717 (by decide +kernel))
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p382613159 : Nat.Prime 382613159 :=
  certified_prime (a:=11) (f:=[(2, 1), (9781, 1), (19559, 1)]) (.cons p2 (.cons p9781 (.cons p19559 .nil))) (by decide +kernel)
private theorem p3060905273 : Nat.Prime 3060905273 :=
  certified_prime (a:=3) (f:=[(2, 3), (382613159, 1)]) (.cons p2 (.cons p382613159 .nil)) (by decide +kernel)
private theorem p6121810547 : Nat.Prime 6121810547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3060905273, 1)]) (.cons p2 (.cons p3060905273 .nil)) (by decide +kernel)
private theorem p165133 : Nat.Prime 165133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p6121810577 : Nat.Prime 6121810577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (7, 1), (331, 1), (165133, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p165133 .nil)))) (by decide +kernel)
private theorem row19559 : Covered 19559 19560 :=
  one (certified_pair (j:=19559) (d:=15) p6121810547 p6121810577 (by decide +kernel))
private theorem p101281 : Nat.Prime 101281 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p6122436451 : Nat.Prime 6122436451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (31, 1), (101281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 (.cons p101281 .nil)))))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6122436577 : Nat.Prime 6122436577 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (17, 1), (19, 1), (47, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p47 (.cons p4201 .nil)))))) (by decide +kernel)
private theorem row19560 : Covered 19560 19561 :=
  one (certified_pair (j:=19560) (d:=63) p6122436451 p6122436577 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p1466953 : Nat.Prime 1466953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (3217, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3217 .nil)))) (by decide +kernel)
private theorem p6123061823 : Nat.Prime 6123061823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2087, 1), (1466953, 1)]) (.cons p2 (.cons p2087 (.cons p1466953 .nil))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p1530765793 : Nat.Prime 1530765793 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (1123, 1), (4733, 1)]) (.cons p2 (.cons p3 (.cons p1123 (.cons p4733 .nil)))) (by decide +kernel)
private theorem p6123063173 : Nat.Prime 6123063173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1530765793, 1)]) (.cons p2 (.cons p1530765793 .nil)) (by decide +kernel)
private theorem row19561 : Covered 19561 19562 :=
  one (certified_pair (j:=19561) (d:=675) p6123061823 p6123063173 (by decide +kernel))
private theorem p62201 : Nat.Prime 62201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p6123688451 : Nat.Prime 6123688451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (179, 1), (62201, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p179 (.cons p62201 .nil))))) (by decide +kernel)
private theorem p20983 : Nat.Prime 20983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p629491 : Nat.Prime 629491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (20983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20983 .nil)))) (by decide +kernel)
private theorem p47841317 : Nat.Prime 47841317 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (629491, 1)]) (.cons p2 (.cons p19 (.cons p629491 .nil))) (by decide +kernel)
private theorem p6123688577 : Nat.Prime 6123688577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (47841317, 1)]) (.cons p2 (.cons p47841317 .nil)) (by decide +kernel)
private theorem row19562 : Covered 19562 19563 :=
  one (certified_pair (j:=19562) (d:=63) p6123688451 p6123688577 (by decide +kernel))
private theorem p12151417 : Nat.Prime 12151417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (53, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p53 (.cons p233 .nil))))) (by decide +kernel)
private theorem p72908503 : Nat.Prime 72908503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12151417, 1)]) (.cons p2 (.cons p3 (.cons p12151417 .nil))) (by decide +kernel)
private theorem p6124314253 : Nat.Prime 6124314253 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (72908503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p72908503 .nil)))) (by decide +kernel)
private theorem p336871 : Nat.Prime 336871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p197 .nil))))) (by decide +kernel)
private theorem p68047943 : Nat.Prime 68047943 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (336871, 1)]) (.cons p2 (.cons p101 (.cons p336871 .nil))) (by decide +kernel)
private theorem p6124314871 : Nat.Prime 6124314871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (68047943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p68047943 .nil)))) (by decide +kernel)
private theorem row19563 : Covered 19563 19564 :=
  one (certified_pair (j:=19563) (d:=309) p6124314253 p6124314871 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p278406361 : Nat.Prime 278406361 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (193, 1), (4007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p4007 .nil))))) (by decide +kernel)
private theorem p6124939943 : Nat.Prime 6124939943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (278406361, 1)]) (.cons p2 (.cons p11 (.cons p278406361 .nil))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p43749581 : Nat.Prime 43749581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (137, 1), (2281, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 (.cons p2281 .nil))))) (by decide +kernel)
private theorem p6124941341 : Nat.Prime 6124941341 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (43749581, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43749581 .nil)))) (by decide +kernel)
private theorem row19564 : Covered 19564 19565 :=
  one (certified_pair (j:=19564) (d:=699) p6124939943 p6124941341 (by decide +kernel))
private theorem p43137793 : Nat.Prime 43137793 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 3), (79, 2)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p6125566607 : Nat.Prime 6125566607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (71, 1), (43137793, 1)]) (.cons p2 (.cons p71 (.cons p43137793 .nil))) (by decide +kernel)
private theorem p22291 : Nat.Prime 22291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p743 .nil)))) (by decide +kernel)
private theorem p61255669 : Nat.Prime 61255669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (229, 1), (22291, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p22291 .nil)))) (by decide +kernel)
private theorem p6125566901 : Nat.Prime 6125566901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (61255669, 1)]) (.cons p2 (.cons p5 (.cons p61255669 .nil))) (by decide +kernel)
private theorem row19565 : Covered 19565 19566 :=
  one (certified_pair (j:=19565) (d:=147) p6125566607 p6125566901 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p92821103 : Nat.Prime 92821103 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (1297, 1), (3253, 1)]) (.cons p2 (.cons p11 (.cons p1297 (.cons p3253 .nil)))) (by decide +kernel)
private theorem p6126192799 : Nat.Prime 6126192799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (92821103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p92821103 .nil)))) (by decide +kernel)
private theorem p15137 : Nat.Prime 15137 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p90823 : Nat.Prime 90823 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (15137, 1)]) (.cons p2 (.cons p3 (.cons p15137 .nil))) (by decide +kernel)
private theorem p6126192997 : Nat.Prime 6126192997 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (73, 1), (90823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p73 (.cons p90823 .nil)))))) (by decide +kernel)
private theorem row19566 : Covered 19566 19567 :=
  one (certified_pair (j:=19566) (d:=99) p6126192799 p6126192997 (by decide +kernel))
private theorem p81953 : Nat.Prime 81953 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (197, 1)]) (.cons p2 (.cons p13 (.cons p197 .nil))) (by decide +kernel)
private theorem p491719 : Nat.Prime 491719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (81953, 1)]) (.cons p2 (.cons p3 (.cons p81953 .nil))) (by decide +kernel)
private theorem p6126818741 : Nat.Prime 6126818741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (89, 1), (491719, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p491719 .nil))))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p6290369 : Nat.Prime 6290369 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (19, 1), (739, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p739 .nil)))) (by decide +kernel)
private theorem p6126819407 : Nat.Prime 6126819407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (487, 1), (6290369, 1)]) (.cons p2 (.cons p487 (.cons p6290369 .nil))) (by decide +kernel)
private theorem row19567 : Covered 19567 19568 :=
  one (certified_pair (j:=19567) (d:=333) p6126818741 p6126819407 (by decide +kernel))
private theorem p12697 : Nat.Prime 12697 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p48259 : Nat.Prime 48259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p6127445231 : Nat.Prime 6127445231 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (12697, 1), (48259, 1)]) (.cons p2 (.cons p5 (.cons p12697 (.cons p48259 .nil)))) (by decide +kernel)
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2408587 : Nat.Prime 2408587 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (9791, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p9791 .nil)))) (by decide +kernel)
private theorem p1531861333 : Nat.Prime 1531861333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (2408587, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p2408587 .nil)))) (by decide +kernel)
private theorem p6127445333 : Nat.Prime 6127445333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1531861333, 1)]) (.cons p2 (.cons p1531861333 .nil)) (by decide +kernel)
private theorem row19568 : Covered 19568 19569 :=
  one (certified_pair (j:=19568) (d:=51) p6127445231 p6127445333 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p11701 : Nat.Prime 11701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6128071123 : Nat.Prime 6128071123 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (457, 1), (11701, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p457 (.cons p11701 .nil))))) (by decide +kernel)
private theorem p127033 : Nat.Prime 127033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (67, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6128071921 : Nat.Prime 6128071921 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (67, 1), (127033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p127033 .nil))))) (by decide +kernel)
private theorem row19569 : Covered 19569 19570 :=
  one (certified_pair (j:=19569) (d:=399) p6128071123 p6128071921 (by decide +kernel))
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p26041 : Nat.Prime 26041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p6128697269 : Nat.Prime 6128697269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (3461, 1), (26041, 1)]) (.cons p2 (.cons p17 (.cons p3461 (.cons p26041 .nil)))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1292429 : Nat.Prime 1292429 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (3331, 1)]) (.cons p2 (.cons p97 (.cons p3331 .nil))) (by decide +kernel)
private theorem p6128698319 : Nat.Prime 6128698319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2371, 1), (1292429, 1)]) (.cons p2 (.cons p2371 (.cons p1292429 .nil))) (by decide +kernel)
private theorem row19570 : Covered 19570 19571 :=
  one (certified_pair (j:=19570) (d:=525) p6128697269 p6128698319 (by decide +kernel))
private theorem p196201 : Nat.Prime 196201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1962011 : Nat.Prime 1962011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (196201, 1)]) (.cons p2 (.cons p5 (.cons p196201 .nil))) (by decide +kernel)
private theorem p3924023 : Nat.Prime 3924023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1962011, 1)]) (.cons p2 (.cons p1962011 .nil)) (by decide +kernel)
private theorem p6129323927 : Nat.Prime 6129323927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (71, 1), (3924023, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p3924023 .nil)))) (by decide +kernel)
private theorem p291817 : Nat.Prime 291817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 .nil)))) (by decide +kernel)
private theorem p6129324269 : Nat.Prime 6129324269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (89, 1), (291817, 1)]) (.cons p2 (.cons p59 (.cons p89 (.cons p291817 .nil)))) (by decide +kernel)
private theorem row19571 : Covered 19571 19572 :=
  one (certified_pair (j:=19571) (d:=171) p6129323927 p6129324269 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p6129950311 : Nat.Prime 6129950311 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (2011, 1), (3079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2011 (.cons p3079 .nil)))))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p14923 : Nat.Prime 14923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p34231 : Nat.Prime 34231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p163 .nil))))) (by decide +kernel)
private theorem p6129950557 : Nat.Prime 6129950557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (14923, 1), (34231, 1)]) (.cons p2 (.cons p3 (.cons p14923 (.cons p34231 .nil)))) (by decide +kernel)
private theorem row19572 : Covered 19572 19573 :=
  one (certified_pair (j:=19572) (d:=123) p6129950311 p6129950557 (by decide +kernel))
private theorem p70379 : Nat.Prime 70379 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (457, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p457 .nil)))) (by decide +kernel)
private theorem p2955919 : Nat.Prime 2955919 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (70379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p70379 .nil)))) (by decide +kernel)
private theorem p6130576007 : Nat.Prime 6130576007 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (17, 1), (61, 1), (2955919, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p2955919 .nil)))) (by decide +kernel)
private theorem p10837 : Nat.Prime 10837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6130577597 : Nat.Prime 6130577597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (23, 1), (43, 1), (10837, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p43 (.cons p10837 .nil)))))) (by decide +kernel)
private theorem row19573 : Covered 19573 19574 :=
  one (certified_pair (j:=19573) (d:=795) p6130576007 p6130577597 (by decide +kernel))
private theorem p98890361 : Nat.Prime 98890361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (41, 1), (3547, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p3547 .nil))))) (by decide +kernel)
private theorem p6131202383 : Nat.Prime 6131202383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (98890361, 1)]) (.cons p2 (.cons p31 (.cons p98890361 .nil))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p6131204021 : Nat.Prime 6131204021 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (43, 1), (269, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p269 (.cons p1559 .nil)))))) (by decide +kernel)
private theorem row19574 : Covered 19574 19575 :=
  one (certified_pair (j:=19574) (d:=819) p6131202383 p6131204021 (by decide +kernel))
private theorem p25621 : Nat.Prime 25621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p922357 : Nat.Prime 922357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (25621, 1)]) (.cons p2 (.cons p3 (.cons p25621 .nil))) (by decide +kernel)
private theorem p6131829337 : Nat.Prime 6131829337 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (277, 1), (922357, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p922357 .nil)))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p59887 : Nat.Prime 59887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p6131829931 : Nat.Prime 6131829931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (3413, 1), (59887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3413 (.cons p59887 .nil))))) (by decide +kernel)
private theorem row19575 : Covered 19575 19576 :=
  one (certified_pair (j:=19575) (d:=297) p6131829337 p6131829931 (by decide +kernel))
private theorem p196717 : Nat.Prime 196717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p6132455759 : Nat.Prime 6132455759 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (13, 1), (109, 1), (196717, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p109 (.cons p196717 .nil))))) (by decide +kernel)
private theorem p74797 : Nat.Prime 74797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p271 .nil)))) (by decide +kernel)
private theorem p6132456437 : Nat.Prime 6132456437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (199, 1), (74797, 1)]) (.cons p2 (.cons p103 (.cons p199 (.cons p74797 .nil)))) (by decide +kernel)
private theorem row19576 : Covered 19576 19577 :=
  one (certified_pair (j:=19576) (d:=339) p6132455759 p6132456437 (by decide +kernel))
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6724871 : Nat.Prime 6724871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (103, 1), (6529, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p6529 .nil)))) (by decide +kernel)
private theorem p1533270589 : Nat.Prime 1533270589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (6724871, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6724871 .nil)))) (by decide +kernel)
private theorem p6133082357 : Nat.Prime 6133082357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1533270589, 1)]) (.cons p2 (.cons p1533270589 .nil)) (by decide +kernel)
private theorem p16901 : Nat.Prime 16901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p135209 : Nat.Prime 135209 :=
  certified_prime (a:=3) (f:=[(2, 3), (16901, 1)]) (.cons p2 (.cons p16901 .nil)) (by decide +kernel)
private theorem p2433763 : Nat.Prime 2433763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (135209, 1)]) (.cons p2 (.cons p3 (.cons p135209 .nil))) (by decide +kernel)
private theorem p87615469 : Nat.Prime 87615469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2433763, 1)]) (.cons p2 (.cons p3 (.cons p2433763 .nil))) (by decide +kernel)
private theorem p6133082831 : Nat.Prime 6133082831 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (87615469, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p87615469 .nil)))) (by decide +kernel)
private theorem row19577 : Covered 19577 19578 :=
  one (certified_pair (j:=19577) (d:=237) p6133082357 p6133082831 (by decide +kernel))
private theorem p12841 : Nat.Prime 12841 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p6133709107 : Nat.Prime 6133709107 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (223, 1), (12841, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p223 (.cons p12841 .nil)))))) (by decide +kernel)
private theorem p6733 : Nat.Prime 6733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p18979 : Nat.Prime 18979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p3163 .nil))) (by decide +kernel)
private theorem p6133709137 : Nat.Prime 6133709137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (6733, 1), (18979, 1)]) (.cons p2 (.cons p3 (.cons p6733 (.cons p18979 .nil)))) (by decide +kernel)
private theorem row19578 : Covered 19578 19579 :=
  one (certified_pair (j:=19578) (d:=15) p6133709107 p6133709137 (by decide +kernel))
private theorem p155599 : Nat.Prime 155599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (25933, 1)]) (.cons p2 (.cons p3 (.cons p25933 .nil))) (by decide +kernel)
private theorem p6134334977 : Nat.Prime 6134334977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (7, 1), (11, 1), (155599, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p155599 .nil)))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p6134336387 : Nat.Prime 6134336387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (137, 1), (3727, 1), (6007, 1)]) (.cons p2 (.cons p137 (.cons p3727 (.cons p6007 .nil)))) (by decide +kernel)
private theorem row19579 : Covered 19579 19580 :=
  one (certified_pair (j:=19579) (d:=705) p6134334977 p6134336387 (by decide +kernel))
private theorem p3651763 : Nat.Prime 3651763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (103, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 (.cons p311 .nil))))) (by decide +kernel)
private theorem p153374047 : Nat.Prime 153374047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (3651763, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3651763 .nil)))) (by decide +kernel)
private theorem p6134961881 : Nat.Prime 6134961881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (153374047, 1)]) (.cons p2 (.cons p5 (.cons p153374047 .nil))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p209771 : Nat.Prime 209771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1907, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p6134962667 : Nat.Prime 6134962667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (2089, 1), (209771, 1)]) (.cons p2 (.cons p7 (.cons p2089 (.cons p209771 .nil)))) (by decide +kernel)
private theorem row19580 : Covered 19580 19581 :=
  one (certified_pair (j:=19580) (d:=393) p6134961881 p6134962667 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p1549391 : Nat.Prime 1549391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (41, 1), (3779, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p3779 .nil)))) (by decide +kernel)
private theorem p1022598061 : Nat.Prime 1022598061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (1549391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1549391 .nil))))) (by decide +kernel)
private theorem p6135588367 : Nat.Prime 6135588367 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1022598061, 1)]) (.cons p2 (.cons p3 (.cons p1022598061 .nil))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p6135589429 : Nat.Prime 6135589429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (197, 1), (1361, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p1361 (.cons p1907 .nil))))) (by decide +kernel)
private theorem row19581 : Covered 19581 19582 :=
  one (certified_pair (j:=19581) (d:=531) p6135588367 p6135589429 (by decide +kernel))
private theorem p134921 : Nat.Prime 134921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3373, 1)]) (.cons p2 (.cons p5 (.cons p3373 .nil))) (by decide +kernel)
private theorem p809527 : Nat.Prime 809527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (134921, 1)]) (.cons p2 (.cons p3 (.cons p134921 .nil))) (by decide +kernel)
private theorem p8095271 : Nat.Prime 8095271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (809527, 1)]) (.cons p2 (.cons p5 (.cons p809527 .nil))) (by decide +kernel)
private theorem p6136215419 : Nat.Prime 6136215419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (379, 1), (8095271, 1)]) (.cons p2 (.cons p379 (.cons p8095271 .nil))) (by decide +kernel)
private theorem p19583 : Nat.Prime 19583 :=
  certified_prime (a:=5) (f:=[(2, 1), (9791, 1)]) (.cons p2 (.cons p9791 .nil)) (by decide +kernel)
private theorem p45119233 : Nat.Prime 45119233 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 2), (19583, 1)]) (.cons p2 (.cons p3 (.cons p19583 .nil))) (by decide +kernel)
private theorem p6136215689 : Nat.Prime 6136215689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (45119233, 1)]) (.cons p2 (.cons p17 (.cons p45119233 .nil))) (by decide +kernel)
private theorem row19582 : Covered 19582 19583 :=
  one (certified_pair (j:=19582) (d:=135) p6136215419 p6136215689 (by decide +kernel))
private theorem p69736837 : Nat.Prime 69736837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (137, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 (.cons p251 .nil))))) (by decide +kernel)
private theorem p6136841657 : Nat.Prime 6136841657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (69736837, 1)]) (.cons p2 (.cons p11 (.cons p69736837 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p21739 : Nat.Prime 21739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p3623 .nil))) (by decide +kernel)
private theorem p608693 : Nat.Prime 608693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (21739, 1)]) (.cons p2 (.cons p7 (.cons p21739 .nil))) (by decide +kernel)
private theorem p6136842827 : Nat.Prime 6136842827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 2), (608693, 1)]) (.cons p2 (.cons p71 (.cons p608693 .nil))) (by decide +kernel)
private theorem row19583 : Covered 19583 19584 :=
  one (certified_pair (j:=19583) (d:=585) p6136841657 p6136842827 (by decide +kernel))
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6137468917 : Nat.Prime 6137468917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (227, 1), (241, 1), (9349, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p241 (.cons p9349 .nil))))) (by decide +kernel)
private theorem p7717 : Nat.Prime 7717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p6137469007 : Nat.Prime 6137469007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (53, 1), (61, 1), (7717, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p53 (.cons p61 (.cons p7717 .nil)))))) (by decide +kernel)
private theorem row19584 : Covered 19584 19585 :=
  one (certified_pair (j:=19584) (d:=45) p6137468917 p6137469007 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p341879 : Nat.Prime 341879 :=
  certified_prime (a:=13) (f:=[(2, 1), (47, 1), (3637, 1)]) (.cons p2 (.cons p47 (.cons p3637 .nil))) (by decide +kernel)
private theorem p6138095567 : Nat.Prime 6138095567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (47, 1), (191, 1), (341879, 1)]) (.cons p2 (.cons p47 (.cons p191 (.cons p341879 .nil)))) (by decide +kernel)
private theorem p42157 : Nat.Prime 42157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p168629 : Nat.Prime 168629 :=
  certified_prime (a:=2) (f:=[(2, 2), (42157, 1)]) (.cons p2 (.cons p42157 .nil)) (by decide +kernel)
private theorem p23608061 : Nat.Prime 23608061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (168629, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p168629 .nil)))) (by decide +kernel)
private theorem p6138095861 : Nat.Prime 6138095861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (23608061, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23608061 .nil)))) (by decide +kernel)
private theorem row19585 : Covered 19585 19586 :=
  one (certified_pair (j:=19585) (d:=147) p6138095567 p6138095861 (by decide +kernel))
private theorem p6805679 : Nat.Prime 6805679 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (31, 1), (587, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31 (.cons p587 .nil))))) (by decide +kernel)
private theorem p6138722459 : Nat.Prime 6138722459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (6805679, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p6805679 .nil)))) (by decide +kernel)
private theorem p1046849 : Nat.Prime 1046849 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (1487, 1)]) (.cons p2 (.cons p11 (.cons p1487 .nil))) (by decide +kernel)
private theorem p6138722537 : Nat.Prime 6138722537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (733, 1), (1046849, 1)]) (.cons p2 (.cons p733 (.cons p1046849 .nil))) (by decide +kernel)
private theorem row19586 : Covered 19586 19587 :=
  one (certified_pair (j:=19586) (d:=39) p6138722459 p6138722537 (by decide +kernel))
private theorem p2273833 : Nat.Prime 2273833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (11, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p6139349101 : Nat.Prime 6139349101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 2), (2273833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2273833 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p6139349527 : Nat.Prime 6139349527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (2111, 1), (10313, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2111 (.cons p10313 .nil))))) (by decide +kernel)
private theorem row19587 : Covered 19587 19588 :=
  one (certified_pair (j:=19587) (d:=213) p6139349101 p6139349527 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6139975451 : Nat.Prime 6139975451 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 2), (7, 1), (109, 1), (227, 1), (709, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p109 (.cons p227 (.cons p709 .nil)))))) (by decide +kernel)
private theorem p64301 : Nat.Prime 64301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (643, 1)]) (.cons p2 (.cons p5 (.cons p643 .nil))) (by decide +kernel)
private theorem p2057633 : Nat.Prime 2057633 :=
  certified_prime (a:=3) (f:=[(2, 5), (64301, 1)]) (.cons p2 (.cons p64301 .nil)) (by decide +kernel)
private theorem p6139976873 : Nat.Prime 6139976873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (373, 1), (2057633, 1)]) (.cons p2 (.cons p373 (.cons p2057633 .nil))) (by decide +kernel)
private theorem row19588 : Covered 19588 19589 :=
  one (certified_pair (j:=19588) (d:=711) p6139975451 p6139976873 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p6140602733 : Nat.Prime 6140602733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (859, 1), (4391, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p859 (.cons p4391 .nil))))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p65957 : Nat.Prime 65957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1499, 1)]) (.cons p2 (.cons p11 (.cons p1499 .nil))) (by decide +kernel)
private theorem p923399 : Nat.Prime 923399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (65957, 1)]) (.cons p2 (.cons p7 (.cons p65957 .nil))) (by decide +kernel)
private theorem p6140603351 : Nat.Prime 6140603351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (19, 1), (923399, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p923399 .nil))))) (by decide +kernel)
private theorem row19589 : Covered 19589 19590 :=
  one (certified_pair (j:=19589) (d:=309) p6140602733 p6140603351 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2022803 : Nat.Prime 2022803 :=
  certified_prime (a:=2) (f:=[(2, 1), (587, 1), (1723, 1)]) (.cons p2 (.cons p587 (.cons p1723 .nil))) (by decide +kernel)
private theorem p6141229909 : Nat.Prime 6141229909 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (2022803, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p2022803 .nil))))) (by decide +kernel)
private theorem p22369 : Nat.Prime 22369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p45757 : Nat.Prime 45757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6141229999 : Nat.Prime 6141229999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (22369, 1), (45757, 1)]) (.cons p2 (.cons p3 (.cons p22369 (.cons p45757 .nil)))) (by decide +kernel)
private theorem row19590 : Covered 19590 19591 :=
  one (certified_pair (j:=19590) (d:=45) p6141229909 p6141229999 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1054577 : Nat.Prime 1054577 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (3469, 1)]) (.cons p2 (.cons p19 (.cons p3469 .nil))) (by decide +kernel)
private theorem p27419003 : Nat.Prime 27419003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1054577, 1)]) (.cons p2 (.cons p13 (.cons p1054577 .nil))) (by decide +kernel)
private theorem p6141856673 : Nat.Prime 6141856673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (27419003, 1)]) (.cons p2 (.cons p7 (.cons p27419003 .nil))) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p161627819 : Nat.Prime 161627819 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (863, 1), (8513, 1)]) (.cons p2 (.cons p11 (.cons p863 (.cons p8513 .nil)))) (by decide +kernel)
private theorem p6141857123 : Nat.Prime 6141857123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (161627819, 1)]) (.cons p2 (.cons p19 (.cons p161627819 .nil))) (by decide +kernel)
private theorem row19591 : Covered 19591 19592 :=
  one (certified_pair (j:=19591) (d:=225) p6141856673 p6141857123 (by decide +kernel))
private theorem p17981 : Nat.Prime 17981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p35963 : Nat.Prime 35963 :=
  certified_prime (a:=2) (f:=[(2, 1), (17981, 1)]) (.cons p2 (.cons p17981 .nil)) (by decide +kernel)
private theorem p1798151 : Nat.Prime 1798151 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 2), (35963, 1)]) (.cons p2 (.cons p5 (.cons p35963 .nil))) (by decide +kernel)
private theorem p6142483817 : Nat.Prime 6142483817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (61, 1), (1798151, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p1798151 .nil)))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p5076433 : Nat.Prime 5076433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (3917, 1)]) (.cons p2 (.cons p3 (.cons p3917 .nil))) (by decide +kernel)
private theorem p6142483931 : Nat.Prime 6142483931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (5076433, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5076433 .nil)))) (by decide +kernel)
private theorem row19592 : Covered 19592 19593 :=
  one (certified_pair (j:=19592) (d:=57) p6142483817 p6142483931 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1980371 : Nat.Prime 1980371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (1489, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p6143110843 : Nat.Prime 6143110843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (47, 1), (1980371, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p1980371 .nil))))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p17064197 : Nat.Prime 17064197 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (139, 1), (653, 1)]) (.cons p2 (.cons p47 (.cons p139 (.cons p653 .nil)))) (by decide +kernel)
private theorem p6143110921 : Nat.Prime 6143110921 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (17064197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17064197 .nil)))) (by decide +kernel)
private theorem row19593 : Covered 19593 19594 :=
  one (certified_pair (j:=19593) (d:=39) p6143110843 p6143110921 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p48049 : Nat.Prime 48049 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p6143737337 : Nat.Prime 6143737337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (1453, 1), (48049, 1)]) (.cons p2 (.cons p11 (.cons p1453 (.cons p48049 .nil)))) (by decide +kernel)
private theorem p15916421 : Nat.Prime 15916421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (17, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p277 .nil))))) (by decide +kernel)
private theorem p6143738507 : Nat.Prime 6143738507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (193, 1), (15916421, 1)]) (.cons p2 (.cons p193 (.cons p15916421 .nil))) (by decide +kernel)
private theorem row19594 : Covered 19594 19595 :=
  one (certified_pair (j:=19594) (d:=585) p6143737337 p6143738507 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p151339 : Nat.Prime 151339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2293 .nil)))) (by decide +kernel)
private theorem p8777663 : Nat.Prime 8777663 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (151339, 1)]) (.cons p2 (.cons p29 (.cons p151339 .nil))) (by decide +kernel)
private theorem p122887283 : Nat.Prime 122887283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8777663, 1)]) (.cons p2 (.cons p7 (.cons p8777663 .nil))) (by decide +kernel)
private theorem p6144364151 : Nat.Prime 6144364151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (122887283, 1)]) (.cons p2 (.cons p5 (.cons p122887283 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p6144365837 : Nat.Prime 6144365837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (47, 1), (131, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p47 (.cons p131 (.cons p1229 .nil)))))) (by decide +kernel)
private theorem row19595 : Covered 19595 19596 :=
  one (certified_pair (j:=19595) (d:=843) p6144364151 p6144365837 (by decide +kernel))
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p29761 : Nat.Prime 29761 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6144991759 : Nat.Prime 6144991759 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11471, 1), (29761, 1)]) (.cons p2 (.cons p3 (.cons p11471 (.cons p29761 .nil)))) (by decide +kernel)
private theorem p11638243 : Nat.Prime 11638243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (7, 1), (11, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p311 .nil))))) (by decide +kernel)
private theorem p46552973 : Nat.Prime 46552973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11638243, 1)]) (.cons p2 (.cons p11638243 .nil)) (by decide +kernel)
private theorem p6144992437 : Nat.Prime 6144992437 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (46552973, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p46552973 .nil)))) (by decide +kernel)
private theorem row19596 : Covered 19596 19597 :=
  one (certified_pair (j:=19596) (d:=339) p6144991759 p6144992437 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p151579 : Nat.Prime 151579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p3072809489 : Nat.Prime 3072809489 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (181, 1), (151579, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p151579 .nil)))) (by decide +kernel)
private theorem p6145618979 : Nat.Prime 6145618979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3072809489, 1)]) (.cons p2 (.cons p3072809489 .nil)) (by decide +kernel)
private theorem p77471 : Nat.Prime 77471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (61, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p127 .nil)))) (by decide +kernel)
private theorem p6145619489 : Nat.Prime 6145619489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (37, 1), (67, 1), (77471, 1)]) (.cons p2 (.cons p37 (.cons p67 (.cons p77471 .nil)))) (by decide +kernel)
private theorem row19597 : Covered 19597 19598 :=
  one (certified_pair (j:=19597) (d:=255) p6145618979 p6145619489 (by decide +kernel))
private theorem p79561 : Nat.Prime 79561 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p439017599 : Nat.Prime 439017599 :=
  certified_prime (a:=11) (f:=[(2, 1), (31, 1), (89, 1), (79561, 1)]) (.cons p2 (.cons p31 (.cons p89 (.cons p79561 .nil)))) (by decide +kernel)
private theorem p6146246387 : Nat.Prime 6146246387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (439017599, 1)]) (.cons p2 (.cons p7 (.cons p439017599 .nil))) (by decide +kernel)
private theorem p45337 : Nat.Prime 45337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p1889 .nil))) (by decide +kernel)
private theorem p6146246417 : Nat.Prime 6146246417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (37, 1), (229, 1), (45337, 1)]) (.cons p2 (.cons p37 (.cons p229 (.cons p45337 .nil)))) (by decide +kernel)
private theorem row19598 : Covered 19598 19599 :=
  one (certified_pair (j:=19598) (d:=15) p6146246387 p6146246417 (by decide +kernel))
private theorem p32369 : Nat.Prime 32369 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p6146873101 : Nat.Prime 6146873101 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (211, 1), (32369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p32369 .nil))))) (by decide +kernel)
private theorem p15319 : Nat.Prime 15319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p183829 : Nat.Prime 183829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (15319, 1)]) (.cons p2 (.cons p3 (.cons p15319 .nil))) (by decide +kernel)
private theorem p6146874103 : Nat.Prime 6146874103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (5573, 1), (183829, 1)]) (.cons p2 (.cons p3 (.cons p5573 (.cons p183829 .nil)))) (by decide +kernel)
private theorem row19599 : Covered 19599 19600 :=
  one (certified_pair (j:=19599) (d:=501) p6146873101 p6146874103 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p6147500831 : Nat.Prime 6147500831 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (47, 1), (1747, 1), (7487, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1747 (.cons p7487 .nil))))) (by decide +kernel)
private theorem p6147500837 : Nat.Prime 6147500837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (197, 2), (199, 2)]) (.cons p2 (.cons p197 (.cons p199 .nil))) (by decide +kernel)
private theorem row19600 : Covered 19600 19601 :=
  one (certified_pair (j:=19600) (d:=3) p6147500831 p6147500837 (by decide +kernel))
private theorem p469753 : Nat.Prime 469753 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (23, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7516049 : Nat.Prime 7516049 :=
  certified_prime (a:=3) (f:=[(2, 4), (469753, 1)]) (.cons p2 (.cons p469753 .nil)) (by decide +kernel)
private theorem p6148128083 : Nat.Prime 6148128083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (409, 1), (7516049, 1)]) (.cons p2 (.cons p409 (.cons p7516049 .nil))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p54894001 : Nat.Prime 54894001 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 3), (7, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1307 .nil))))) (by decide +kernel)
private theorem p6148128113 : Nat.Prime 6148128113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (54894001, 1)]) (.cons p2 (.cons p7 (.cons p54894001 .nil))) (by decide +kernel)
private theorem row19601 : Covered 19601 19602 :=
  one (certified_pair (j:=19601) (d:=15) p6148128083 p6148128113 (by decide +kernel))
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p18632591 : Nat.Prime 18632591 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 1), (367, 1), (5077, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p5077 .nil)))) (by decide +kernel)
private theorem p6148755031 : Nat.Prime 6148755031 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (18632591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p18632591 .nil))))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p6148755757 : Nat.Prime 6148755757 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (3, 2), (11, 1), (13, 1), (19, 1), (37, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 (.cons p37 (.cons p1699 .nil))))))) (by decide +kernel)
private theorem row19602 : Covered 19602 19603 :=
  one (certified_pair (j:=19602) (d:=363) p6148755031 p6148755757 (by decide +kernel))
private theorem p1763011 : Nat.Prime 1763011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p28208177 : Nat.Prime 28208177 :=
  certified_prime (a:=3) (f:=[(2, 4), (1763011, 1)]) (.cons p2 (.cons p1763011 .nil)) (by decide +kernel)
private theorem p6149382587 : Nat.Prime 6149382587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (109, 1), (28208177, 1)]) (.cons p2 (.cons p109 (.cons p28208177 .nil))) (by decide +kernel)
private theorem p33420559 : Nat.Prime 33420559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (127, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p127 (.cons p719 .nil))))) (by decide +kernel)
private theorem p6149382857 : Nat.Prime 6149382857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (33420559, 1)]) (.cons p2 (.cons p23 (.cons p33420559 .nil))) (by decide +kernel)
private theorem row19603 : Covered 19603 19604 :=
  one (certified_pair (j:=19603) (d:=135) p6149382587 p6149382857 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p439286429 : Nat.Prime 439286429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3209, 1), (4889, 1)]) (.cons p2 (.cons p7 (.cons p3209 (.cons p4889 .nil)))) (by decide +kernel)
private theorem p6150010007 : Nat.Prime 6150010007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (439286429, 1)]) (.cons p2 (.cons p7 (.cons p439286429 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p6150010157 : Nat.Prime 6150010157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (3947, 1), (9059, 1)]) (.cons p2 (.cons p43 (.cons p3947 (.cons p9059 .nil)))) (by decide +kernel)
private theorem row19604 : Covered 19604 19605 :=
  one (certified_pair (j:=19604) (d:=75) p6150010007 p6150010157 (by decide +kernel))
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p19997 : Nat.Prime 19997 :=
  certified_prime (a:=2) (f:=[(2, 2), (4999, 1)]) (.cons p2 (.cons p4999 .nil)) (by decide +kernel)
private theorem p51263 : Nat.Prime 51263 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p6150637267 : Nat.Prime 6150637267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19997, 1), (51263, 1)]) (.cons p2 (.cons p3 (.cons p19997 (.cons p51263 .nil)))) (by decide +kernel)
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p6150637681 : Nat.Prime 6150637681 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (271, 1), (8597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p271 (.cons p8597 .nil)))))) (by decide +kernel)
private theorem row19605 : Covered 19605 19606 :=
  one (certified_pair (j:=19605) (d:=207) p6150637267 p6150637681 (by decide +kernel))
private theorem p1220489 : Nat.Prime 1220489 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (61, 2)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p109844011 : Nat.Prime 109844011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1220489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1220489 .nil)))) (by decide +kernel)
private theorem p3075632309 : Nat.Prime 3075632309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (109844011, 1)]) (.cons p2 (.cons p7 (.cons p109844011 .nil))) (by decide +kernel)
private theorem p6151264619 : Nat.Prime 6151264619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3075632309, 1)]) (.cons p2 (.cons p3075632309 .nil)) (by decide +kernel)
private theorem p6151265177 : Nat.Prime 6151265177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (17, 1), (23, 1), (67, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p67 (.cons p599 .nil)))))) (by decide +kernel)
private theorem row19606 : Covered 19606 19607 :=
  one (certified_pair (j:=19606) (d:=279) p6151264619 p6151265177 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p20479 : Nat.Prime 20479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p3413 .nil))) (by decide +kernel)
private theorem p6151891601 : Nat.Prime 6151891601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (751, 1), (20479, 1)]) (.cons p2 (.cons p5 (.cons p751 (.cons p20479 .nil)))) (by decide +kernel)
private theorem p503593 : Nat.Prime 503593 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (20983, 1)]) (.cons p2 (.cons p3 (.cons p20983 .nil))) (by decide +kernel)
private theorem p6043117 : Nat.Prime 6043117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (503593, 1)]) (.cons p2 (.cons p3 (.cons p503593 .nil))) (by decide +kernel)
private theorem p6151893107 : Nat.Prime 6151893107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (509, 1), (6043117, 1)]) (.cons p2 (.cons p509 (.cons p6043117 .nil))) (by decide +kernel)
private theorem row19607 : Covered 19607 19608 :=
  one (certified_pair (j:=19607) (d:=753) p6151891601 p6151893107 (by decide +kernel))
private theorem p7013 : Nat.Prime 7013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1753, 1)]) (.cons p2 (.cons p1753 .nil)) (by decide +kernel)
private theorem p6152518927 : Nat.Prime 6152518927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (47, 1), (61, 1), (7013, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p61 (.cons p7013 .nil)))))) (by decide +kernel)
private theorem p6152520757 : Nat.Prime 6152520757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (67, 1), (331, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p67 (.cons p331 (.cons p379 .nil)))))) (by decide +kernel)
private theorem row19608 : Covered 19608 19609 :=
  one (certified_pair (j:=19608) (d:=915) p6152518927 p6152520757 (by decide +kernel))
private theorem p59957 : Nat.Prime 59957 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1153, 1)]) (.cons p2 (.cons p13 (.cons p1153 .nil))) (by decide +kernel)
private theorem p6153147083 : Nat.Prime 6153147083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 2), (97, 1), (59957, 1)]) (.cons p2 (.cons p23 (.cons p97 (.cons p59957 .nil)))) (by decide +kernel)
private theorem p10529 : Nat.Prime 10529 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p153828691 : Nat.Prime 153828691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (487, 1), (10529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p487 (.cons p10529 .nil))))) (by decide +kernel)
private theorem p6153147641 : Nat.Prime 6153147641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (153828691, 1)]) (.cons p2 (.cons p5 (.cons p153828691 .nil))) (by decide +kernel)
private theorem row19609 : Covered 19609 19610 :=
  one (certified_pair (j:=19609) (d:=279) p6153147083 p6153147641 (by decide +kernel))
private theorem p2913719 : Nat.Prime 2913719 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (139, 1), (223, 1)]) (.cons p2 (.cons p47 (.cons p139 (.cons p223 .nil)))) (by decide +kernel)
private theorem p69929257 : Nat.Prime 69929257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2913719, 1)]) (.cons p2 (.cons p3 (.cons p2913719 .nil))) (by decide +kernel)
private theorem p6153774617 : Nat.Prime 6153774617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (69929257, 1)]) (.cons p2 (.cons p11 (.cons p69929257 .nil))) (by decide +kernel)
private theorem p674017 : Nat.Prime 674017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p59 .nil))))) (by decide +kernel)
private theorem p6153775211 : Nat.Prime 6153775211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (83, 1), (674017, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p674017 .nil))))) (by decide +kernel)
private theorem row19610 : Covered 19610 19611 :=
  one (certified_pair (j:=19610) (d:=297) p6153774617 p6153775211 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p203761 : Nat.Prime 203761 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1222567 : Nat.Prime 1222567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (203761, 1)]) (.cons p2 (.cons p3 (.cons p203761 .nil))) (by decide +kernel)
private theorem p6154402279 : Nat.Prime 6154402279 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (839, 1), (1222567, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p1222567 .nil)))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p2220203 : Nat.Prime 2220203 :=
  certified_prime (a:=2) (f:=[(2, 1), (557, 1), (1993, 1)]) (.cons p2 (.cons p557 (.cons p1993 .nil))) (by decide +kernel)
private theorem p6154402717 : Nat.Prime 6154402717 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (2220203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2220203 .nil))))) (by decide +kernel)
private theorem row19611 : Covered 19611 19612 :=
  one (certified_pair (j:=19611) (d:=219) p6154402279 p6154402717 (by decide +kernel))
private theorem p25537 : Nat.Prime 25537 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6155029889 : Nat.Prime 6155029889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (7, 1), (269, 1), (25537, 1)]) (.cons p2 (.cons p7 (.cons p269 (.cons p25537 .nil)))) (by decide +kernel)
private theorem p3077515169 : Nat.Prime 3077515169 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 2), (13, 1), (17, 1), (83, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p83 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p6155030339 : Nat.Prime 6155030339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3077515169, 1)]) (.cons p2 (.cons p3077515169 .nil)) (by decide +kernel)
private theorem row19612 : Covered 19612 19613 :=
  one (certified_pair (j:=19612) (d:=225) p6155029889 p6155030339 (by decide +kernel))
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6155657051 : Nat.Prime 6155657051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (199, 1), (32561, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p199 (.cons p32561 .nil))))) (by decide +kernel)
private theorem p422083 : Nat.Prime 422083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (131, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p179 .nil)))) (by decide +kernel)
private theorem p6155658473 : Nat.Prime 6155658473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1823, 1), (422083, 1)]) (.cons p2 (.cons p1823 (.cons p422083 .nil))) (by decide +kernel)
private theorem row19613 : Covered 19613 19614 :=
  one (certified_pair (j:=19613) (d:=711) p6155657051 p6155658473 (by decide +kernel))
private theorem p30177869 : Nat.Prime 30177869 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (719, 1), (1499, 1)]) (.cons p2 (.cons p7 (.cons p719 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p6156285277 : Nat.Prime 6156285277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (30177869, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p30177869 .nil)))) (by decide +kernel)
private theorem p66553 : Nat.Prime 66553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 .nil)))) (by decide +kernel)
private theorem p6156285607 : Nat.Prime 6156285607 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (571, 1), (66553, 1)]) (.cons p2 (.cons p3 (.cons p571 (.cons p66553 .nil)))) (by decide +kernel)
private theorem row19614 : Covered 19614 19615 :=
  one (certified_pair (j:=19614) (d:=165) p6156285277 p6156285607 (by decide +kernel))
private theorem p30661 : Nat.Prime 30661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 .nil))))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p100403 : Nat.Prime 100403 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2953, 1)]) (.cons p2 (.cons p17 (.cons p2953 .nil))) (by decide +kernel)
private theorem p6156912767 : Nat.Prime 6156912767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (30661, 1), (100403, 1)]) (.cons p2 (.cons p30661 (.cons p100403 .nil))) (by decide +kernel)
private theorem p6156913541 : Nat.Prime 6156913541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (101, 1), (131, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p101 (.cons p131 (.cons p439 .nil)))))) (by decide +kernel)
private theorem row19615 : Covered 19615 19616 :=
  one (certified_pair (j:=19615) (d:=387) p6156912767 p6156913541 (by decide +kernel))
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p160637 : Nat.Prime 160637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (5737, 1)]) (.cons p2 (.cons p7 (.cons p5737 .nil))) (by decide +kernel)
private theorem p2248919 : Nat.Prime 2248919 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (160637, 1)]) (.cons p2 (.cons p7 (.cons p160637 .nil))) (by decide +kernel)
private theorem p6157540223 : Nat.Prime 6157540223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 2), (2248919, 1)]) (.cons p2 (.cons p37 (.cons p2248919 .nil))) (by decide +kernel)
private theorem p19739 : Nat.Prime 19739 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (139, 1)]) (.cons p2 (.cons p71 (.cons p139 .nil))) (by decide +kernel)
private theorem p6157541573 : Nat.Prime 6157541573 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (857, 1), (19739, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p857 (.cons p19739 .nil))))) (by decide +kernel)
private theorem row19616 : Covered 19616 19617 :=
  one (certified_pair (j:=19616) (d:=675) p6157540223 p6157541573 (by decide +kernel))
private theorem p18503 : Nat.Prime 18503 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 2)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p205272283 : Nat.Prime 205272283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 2), (18503, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p18503 .nil)))) (by decide +kernel)
private theorem p6158168491 : Nat.Prime 6158168491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (205272283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p205272283 .nil)))) (by decide +kernel)
private theorem p6158168857 : Nat.Prime 6158168857 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 4), (7, 1), (23, 1), (67, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p67 (.cons p881 .nil)))))) (by decide +kernel)
private theorem row19617 : Covered 19617 19618 :=
  one (certified_pair (j:=19617) (d:=183) p6158168491 p6158168857 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p199909 : Nat.Prime 199909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (617, 1)]) (.cons p2 (.cons p3 (.cons p617 .nil))) (by decide +kernel)
private theorem p6158796473 : Nat.Prime 6158796473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3851, 1), (199909, 1)]) (.cons p2 (.cons p3851 (.cons p199909 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p11171 : Nat.Prime 11171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p1117 .nil))) (by decide +kernel)
private theorem p7998437 : Nat.Prime 7998437 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (11171, 1)]) (.cons p2 (.cons p179 (.cons p11171 .nil))) (by decide +kernel)
private theorem p6158796491 : Nat.Prime 6158796491 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (7998437, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p7998437 .nil))))) (by decide +kernel)
private theorem row19618 : Covered 19618 19619 :=
  one (certified_pair (j:=19618) (d:=9) p6158796473 p6158796491 (by decide +kernel))
private theorem p11867 : Nat.Prime 11867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (349, 1)]) (.cons p2 (.cons p17 (.cons p349 .nil))) (by decide +kernel)
private theorem p19963 : Nat.Prime 19963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p6159423947 : Nat.Prime 6159423947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (11867, 1), (19963, 1)]) (.cons p2 (.cons p13 (.cons p11867 (.cons p19963 .nil)))) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p769928087 : Nat.Prime 769928087 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (461, 1), (10061, 1)]) (.cons p2 (.cons p83 (.cons p461 (.cons p10061 .nil)))) (by decide +kernel)
private theorem p6159424697 : Nat.Prime 6159424697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (769928087, 1)]) (.cons p2 (.cons p769928087 .nil)) (by decide +kernel)
private theorem row19619 : Covered 19619 19620 :=
  one (certified_pair (j:=19619) (d:=375) p6159423947 p6159424697 (by decide +kernel))
private theorem p24444649 : Nat.Prime 24444649 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 2), (467, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p727 .nil)))) (by decide +kernel)
private theorem p6160051549 : Nat.Prime 6160051549 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (24444649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24444649 .nil)))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p22613 : Nat.Prime 22613 :=
  certified_prime (a:=2) (f:=[(2, 2), (5653, 1)]) (.cons p2 (.cons p5653 .nil)) (by decide +kernel)
private theorem p21844159 : Nat.Prime 21844159 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (22613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p22613 .nil))))) (by decide +kernel)
private theorem p6160052839 : Nat.Prime 6160052839 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 1), (47, 1), (21844159, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p21844159 .nil)))) (by decide +kernel)
private theorem row19620 : Covered 19620 19621 :=
  one (certified_pair (j:=19620) (d:=645) p6160051549 p6160052839 (by decide +kernel))
private theorem p5746903 : Nat.Prime 5746903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (293, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 (.cons p467 .nil))))) (by decide +kernel)
private theorem p6160680017 : Nat.Prime 6160680017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (67, 1), (5746903, 1)]) (.cons p2 (.cons p67 (.cons p5746903 .nil))) (by decide +kernel)
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p4717213 : Nat.Prime 4717213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (53, 1), (7417, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p7417 .nil)))) (by decide +kernel)
private theorem p6160680179 : Nat.Prime 6160680179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (653, 1), (4717213, 1)]) (.cons p2 (.cons p653 (.cons p4717213 .nil))) (by decide +kernel)
private theorem row19621 : Covered 19621 19622 :=
  one (certified_pair (j:=19621) (d:=81) p6160680017 p6160680179 (by decide +kernel))
private theorem p4550449 : Nat.Prime 4550449 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (29, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p467 .nil))))) (by decide +kernel)
private theorem p6161307947 : Nat.Prime 6161307947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (677, 1), (4550449, 1)]) (.cons p2 (.cons p677 (.cons p4550449 .nil))) (by decide +kernel)
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p6161308121 : Nat.Prime 6161308121 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (2003, 1), (6991, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2003 (.cons p6991 .nil))))) (by decide +kernel)
private theorem row19622 : Covered 19622 19623 :=
  one (certified_pair (j:=19622) (d:=87) p6161307947 p6161308121 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p6161935501 : Nat.Prime 6161935501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 3), (7, 1), (199, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p199 (.cons p983 .nil)))))) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p14639 : Nat.Prime 14639 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (563, 1)]) (.cons p2 (.cons p13 (.cons p563 .nil))) (by decide +kernel)
private theorem p204947 : Nat.Prime 204947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (14639, 1)]) (.cons p2 (.cons p7 (.cons p14639 .nil))) (by decide +kernel)
private theorem p6161936503 : Nat.Prime 6161936503 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5011, 1), (204947, 1)]) (.cons p2 (.cons p3 (.cons p5011 (.cons p204947 .nil)))) (by decide +kernel)
private theorem row19623 : Covered 19623 19624 :=
  one (certified_pair (j:=19623) (d:=501) p6161935501 p6161936503 (by decide +kernel))
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p6162563867 : Nat.Prime 6162563867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (137, 1), (3119, 1), (7211, 1)]) (.cons p2 (.cons p137 (.cons p3119 (.cons p7211 .nil)))) (by decide +kernel)
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p793327 : Nat.Prime 793327 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (6959, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6959 .nil)))) (by decide +kernel)
private theorem p6162564137 : Nat.Prime 6162564137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (971, 1), (793327, 1)]) (.cons p2 (.cons p971 (.cons p793327 .nil))) (by decide +kernel)
private theorem row19624 : Covered 19624 19625 :=
  one (certified_pair (j:=19624) (d:=135) p6162563867 p6162564137 (by decide +kernel))
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p594329 : Nat.Prime 594329 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (10613, 1)]) (.cons p2 (.cons p7 (.cons p10613 .nil))) (by decide +kernel)
private theorem p6163191731 : Nat.Prime 6163191731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (61, 1), (594329, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p61 (.cons p594329 .nil))))) (by decide +kernel)
private theorem p93427 : Nat.Prime 93427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p677 .nil)))) (by decide +kernel)
private theorem p6163192337 : Nat.Prime 6163192337 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (7, 1), (19, 1), (31, 1), (93427, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 (.cons p93427 .nil))))) (by decide +kernel)
private theorem row19625 : Covered 19625 19626 :=
  one (certified_pair (j:=19625) (d:=303) p6163191731 p6163192337 (by decide +kernel))
private theorem p5350537 : Nat.Prime 5350537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (23, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p359 .nil)))) (by decide +kernel)
private theorem p342434369 : Nat.Prime 342434369 :=
  certified_prime (a:=3) (f:=[(2, 6), (5350537, 1)]) (.cons p2 (.cons p5350537 .nil)) (by decide +kernel)
private theorem p6163818643 : Nat.Prime 6163818643 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (342434369, 1)]) (.cons p2 (.cons p3 (.cons p342434369 .nil))) (by decide +kernel)
private theorem p3057451 : Nat.Prime 3057451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p18344707 : Nat.Prime 18344707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3057451, 1)]) (.cons p2 (.cons p3 (.cons p3057451 .nil))) (by decide +kernel)
private theorem p6163821553 : Nat.Prime 6163821553 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (18344707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p18344707 .nil)))) (by decide +kernel)
private theorem row19626 : Covered 19626 19627 :=
  one (certified_pair (j:=19626) (d:=1455) p6163818643 p6163821553 (by decide +kernel))
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6164448041 : Nat.Prime 6164448041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (937, 1), (7151, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p937 (.cons p7151 .nil))))) (by decide +kernel)
private theorem p73681 : Nat.Prime 73681 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p307 .nil)))) (by decide +kernel)
private theorem p5305033 : Nat.Prime 5305033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (73681, 1)]) (.cons p2 (.cons p3 (.cons p73681 .nil))) (by decide +kernel)
private theorem p6164448347 : Nat.Prime 6164448347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (83, 1), (5305033, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p5305033 .nil)))) (by decide +kernel)
private theorem row19627 : Covered 19627 19628 :=
  one (certified_pair (j:=19627) (d:=153) p6164448041 p6164448347 (by decide +kernel))
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p3145447 : Nat.Prime 3145447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (31, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p6165076121 : Nat.Prime 6165076121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (3145447, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3145447 .nil)))) (by decide +kernel)
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p26119 : Nat.Prime 26119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p6165076523 : Nat.Prime 6165076523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (10729, 1), (26119, 1)]) (.cons p2 (.cons p11 (.cons p10729 (.cons p26119 .nil)))) (by decide +kernel)
private theorem row19628 : Covered 19628 19629 :=
  one (certified_pair (j:=19628) (d:=201) p6165076121 p6165076523 (by decide +kernel))
private theorem p34253911 : Nat.Prime 34253911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (107, 1), (3557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p3557 .nil))))) (by decide +kernel)
private theorem p6165703981 : Nat.Prime 6165703981 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (34253911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p34253911 .nil)))) (by decide +kernel)
private theorem p1027617497 : Nat.Prime 1027617497 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (73, 1), (89, 1), (1163, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p89 (.cons p1163 .nil))))) (by decide +kernel)
private theorem p6165704983 : Nat.Prime 6165704983 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1027617497, 1)]) (.cons p2 (.cons p3 (.cons p1027617497 .nil))) (by decide +kernel)
private theorem row19629 : Covered 19629 19630 :=
  one (certified_pair (j:=19629) (d:=501) p6165703981 p6165704983 (by decide +kernel))
private theorem p799369 : Nat.Prime 799369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p6166332467 : Nat.Prime 6166332467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (29, 1), (799369, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p799369 .nil))))) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p19079 : Nat.Prime 19079 :=
  certified_prime (a:=7) (f:=[(2, 1), (9539, 1)]) (.cons p2 (.cons p9539 .nil)) (by decide +kernel)
private theorem p77079161 : Nat.Prime 77079161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (101, 1), (19079, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p19079 .nil)))) (by decide +kernel)
private theorem p6166332881 : Nat.Prime 6166332881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (77079161, 1)]) (.cons p2 (.cons p5 (.cons p77079161 .nil))) (by decide +kernel)
private theorem row19630 : Covered 19630 19631 :=
  one (certified_pair (j:=19630) (d:=207) p6166332467 p6166332881 (by decide +kernel))
private theorem p18133 : Nat.Prime 18133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p6166960769 : Nat.Prime 6166960769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (2657, 1), (18133, 1)]) (.cons p2 (.cons p2657 (.cons p18133 .nil))) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p9547 : Nat.Prime 9547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6166961027 : Nat.Prime 6166961027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (4549, 1), (9547, 1)]) (.cons p2 (.cons p71 (.cons p4549 (.cons p9547 .nil)))) (by decide +kernel)
private theorem row19631 : Covered 19631 19632 :=
  one (certified_pair (j:=19631) (d:=129) p6166960769 p6166961027 (by decide +kernel))
private theorem p3096179 : Nat.Prime 3096179 :=
  certified_prime (a:=2) (f:=[(2, 1), (1201, 1), (1289, 1)]) (.cons p2 (.cons p1201 (.cons p1289 .nil))) (by decide +kernel)
private theorem p6167588569 : Nat.Prime 6167588569 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (83, 1), (3096179, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3096179 .nil)))) (by decide +kernel)
private theorem p12535751 : Nat.Prime 12535751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (41, 1), (1223, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p25071503 : Nat.Prime 25071503 :=
  certified_prime (a:=5) (f:=[(2, 1), (12535751, 1)]) (.cons p2 (.cons p12535751 .nil)) (by decide +kernel)
private theorem p6167589739 : Nat.Prime 6167589739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (25071503, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p25071503 .nil)))) (by decide +kernel)
private theorem row19632 : Covered 19632 19633 :=
  one (certified_pair (j:=19632) (d:=585) p6167588569 p6167589739 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p6168216671 : Nat.Prime 6168216671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (1663, 1), (4817, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1663 (.cons p4817 .nil)))))) (by decide +kernel)
private theorem p386383 : Nat.Prime 386383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p907 .nil)))) (by decide +kernel)
private theorem p6168218213 : Nat.Prime 6168218213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (307, 1), (386383, 1)]) (.cons p2 (.cons p13 (.cons p307 (.cons p386383 .nil)))) (by decide +kernel)
private theorem row19633 : Covered 19633 19634 :=
  one (certified_pair (j:=19633) (d:=771) p6168216671 p6168218213 (by decide +kernel))
private theorem p354043 : Nat.Prime 354043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p89 .nil))))) (by decide +kernel)
private theorem p12745549 : Nat.Prime 12745549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (354043, 1)]) (.cons p2 (.cons p3 (.cons p354043 .nil))) (by decide +kernel)
private theorem p6168845717 : Nat.Prime 6168845717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (12745549, 1)]) (.cons p2 (.cons p11 (.cons p12745549 .nil))) (by decide +kernel)
private theorem p759523 : Nat.Prime 759523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p6168845807 : Nat.Prime 6168845807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (131, 1), (759523, 1)]) (.cons p2 (.cons p31 (.cons p131 (.cons p759523 .nil)))) (by decide +kernel)
private theorem row19634 : Covered 19634 19635 :=
  one (certified_pair (j:=19634) (d:=45) p6168845717 p6168845807 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p6169473997 : Nat.Prime 6169473997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (83, 1), (877, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p877 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p470593 : Nat.Prime 470593 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6169474231 : Nat.Prime 6169474231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (23, 1), (470593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p470593 .nil)))))) (by decide +kernel)
private theorem row19635 : Covered 19635 19636 :=
  one (certified_pair (j:=19635) (d:=117) p6169473997 p6169474231 (by decide +kernel))
private theorem p3085051181 : Nat.Prime 3085051181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (31, 1), (67, 1), (3229, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 (.cons p67 (.cons p3229 .nil)))))) (by decide +kernel)
private theorem p6170102363 : Nat.Prime 6170102363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3085051181, 1)]) (.cons p2 (.cons p3085051181 .nil)) (by decide +kernel)
private theorem p10151 : Nat.Prime 10151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p75979 : Nat.Prime 75979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6170102633 : Nat.Prime 6170102633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (10151, 1), (75979, 1)]) (.cons p2 (.cons p10151 (.cons p75979 .nil))) (by decide +kernel)
private theorem row19636 : Covered 19636 19637 :=
  one (certified_pair (j:=19636) (d:=135) p6170102363 p6170102633 (by decide +kernel))
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p20389 : Nat.Prime 20389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p1699 .nil))) (by decide +kernel)
private theorem p6170730851 : Nat.Prime 6170730851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (6053, 1), (20389, 1)]) (.cons p2 (.cons p5 (.cons p6053 (.cons p20389 .nil)))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p372269 : Nat.Prime 372269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (7159, 1)]) (.cons p2 (.cons p13 (.cons p7159 .nil))) (by decide +kernel)
private theorem p192835343 : Nat.Prime 192835343 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (372269, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p372269 .nil)))) (by decide +kernel)
private theorem p6170730977 : Nat.Prime 6170730977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (192835343, 1)]) (.cons p2 (.cons p192835343 .nil)) (by decide +kernel)
private theorem row19637 : Covered 19637 19638 :=
  one (certified_pair (j:=19637) (d:=63) p6170730851 p6170730977 (by decide +kernel))
private theorem p78277 : Nat.Prime 78277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p593 .nil)))) (by decide +kernel)
private theorem p514279891 : Nat.Prime 514279891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (73, 1), (78277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p78277 .nil))))) (by decide +kernel)
private theorem p6171358693 : Nat.Prime 6171358693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (514279891, 1)]) (.cons p2 (.cons p3 (.cons p514279891 .nil))) (by decide +kernel)
private theorem p22343 : Nat.Prime 22343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11171, 1)]) (.cons p2 (.cons p11171 .nil)) (by decide +kernel)
private theorem p6171360031 : Nat.Prime 6171360031 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (11, 1), (31, 1), (22343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p22343 .nil)))))) (by decide +kernel)
private theorem row19638 : Covered 19638 19639 :=
  one (certified_pair (j:=19638) (d:=669) p6171358693 p6171360031 (by decide +kernel))
private theorem p85513 : Nat.Prime 85513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p509 .nil)))) (by decide +kernel)
private theorem p4446677 : Nat.Prime 4446677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (85513, 1)]) (.cons p2 (.cons p13 (.cons p85513 .nil))) (by decide +kernel)
private theorem p6171987677 : Nat.Prime 6171987677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (347, 1), (4446677, 1)]) (.cons p2 (.cons p347 (.cons p4446677 .nil))) (by decide +kernel)
private theorem p9554161 : Nat.Prime 9554161 :=
  certified_prime (a:=43) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p6171988007 : Nat.Prime 6171988007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (9554161, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p9554161 .nil)))) (by decide +kernel)
private theorem row19639 : Covered 19639 19640 :=
  one (certified_pair (j:=19639) (d:=165) p6171987677 p6171988007 (by decide +kernel))
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p64298083 : Nat.Prime 64298083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (59, 1), (4909, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 (.cons p4909 .nil))))) (by decide +kernel)
private theorem p771576997 : Nat.Prime 771576997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (64298083, 1)]) (.cons p2 (.cons p3 (.cons p64298083 .nil))) (by decide +kernel)
private theorem p3086307989 : Nat.Prime 3086307989 :=
  certified_prime (a:=2) (f:=[(2, 2), (771576997, 1)]) (.cons p2 (.cons p771576997 .nil)) (by decide +kernel)
private theorem p6172615979 : Nat.Prime 6172615979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3086307989, 1)]) (.cons p2 (.cons p3086307989 .nil)) (by decide +kernel)
private theorem p6172616729 : Nat.Prime 6172616729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (97, 1), (1627, 1), (4889, 1)]) (.cons p2 (.cons p97 (.cons p1627 (.cons p4889 .nil)))) (by decide +kernel)
private theorem row19640 : Covered 19640 19641 :=
  one (certified_pair (j:=19640) (d:=375) p6172615979 p6172616729 (by decide +kernel))
private theorem p17977 : Nat.Prime 17977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p71909 : Nat.Prime 71909 :=
  certified_prime (a:=2) (f:=[(2, 2), (17977, 1)]) (.cons p2 (.cons p17977 .nil)) (by decide +kernel)
private theorem p7047083 : Nat.Prime 7047083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (71909, 1)]) (.cons p2 (.cons p7 (.cons p71909 .nil))) (by decide +kernel)
private theorem p6173244709 : Nat.Prime 6173244709 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (73, 1), (7047083, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p7047083 .nil)))) (by decide +kernel)
private theorem p10301 : Nat.Prime 10301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p99881 : Nat.Prime 99881 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p6173245087 : Nat.Prime 6173245087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (10301, 1), (99881, 1)]) (.cons p2 (.cons p3 (.cons p10301 (.cons p99881 .nil)))) (by decide +kernel)
private theorem row19641 : Covered 19641 19642 :=
  one (certified_pair (j:=19641) (d:=189) p6173244709 p6173245087 (by decide +kernel))
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p6173873441 : Nat.Prime 6173873441 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (23, 1), (61, 1), (3929, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p61 (.cons p3929 .nil)))))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3086936753 : Nat.Prime 3086936753 :=
  certified_prime (a:=3) (f:=[(2, 4), (211, 1), (277, 1), (3301, 1)]) (.cons p2 (.cons p211 (.cons p277 (.cons p3301 .nil)))) (by decide +kernel)
private theorem p6173873507 : Nat.Prime 6173873507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3086936753, 1)]) (.cons p2 (.cons p3086936753 .nil)) (by decide +kernel)
private theorem row19642 : Covered 19642 19643 :=
  one (certified_pair (j:=19642) (d:=33) p6173873441 p6173873507 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p192953183 : Nat.Prime 192953183 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1373, 1), (2423, 1)]) (.cons p2 (.cons p29 (.cons p1373 (.cons p2423 .nil)))) (by decide +kernel)
private theorem p6174501857 : Nat.Prime 6174501857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (192953183, 1)]) (.cons p2 (.cons p192953183 .nil)) (by decide +kernel)
private theorem p1127969 : Nat.Prime 1127969 :=
  certified_prime (a:=3) (f:=[(2, 5), (101, 1), (349, 1)]) (.cons p2 (.cons p101 (.cons p349 .nil))) (by decide +kernel)
private theorem p6174502307 : Nat.Prime 6174502307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (23, 1), (1127969, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p1127969 .nil))))) (by decide +kernel)
private theorem row19643 : Covered 19643 19644 :=
  one (certified_pair (j:=19643) (d:=225) p6174501857 p6174502307 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p343062817 : Nat.Prime 343062817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (37, 1), (59, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 (.cons p1637 .nil))))) (by decide +kernel)
private theorem p6175130707 : Nat.Prime 6175130707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (343062817, 1)]) (.cons p2 (.cons p3 (.cons p343062817 .nil))) (by decide +kernel)
private theorem p48953 : Nat.Prime 48953 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p1762309 : Nat.Prime 1762309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (48953, 1)]) (.cons p2 (.cons p3 (.cons p48953 .nil))) (by decide +kernel)
private theorem p6175130737 : Nat.Prime 6175130737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (73, 1), (1762309, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1762309 .nil)))) (by decide +kernel)
private theorem row19644 : Covered 19644 19645 :=
  one (certified_pair (j:=19644) (d:=15) p6175130707 p6175130737 (by decide +kernel))
private theorem p617575939 : Nat.Prime 617575939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (271, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p271 (.cons p1871 .nil)))))) (by decide +kernel)
private theorem p6175759391 : Nat.Prime 6175759391 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (617575939, 1)]) (.cons p2 (.cons p5 (.cons p617575939 .nil))) (by decide +kernel)
private theorem p39293 : Nat.Prime 39293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6175759397 : Nat.Prime 6175759397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (39293, 2)]) (.cons p2 (.cons p39293 .nil)) (by decide +kernel)
private theorem row19645 : Covered 19645 19646 :=
  one (certified_pair (j:=19645) (d:=3) p6175759391 p6175759397 (by decide +kernel))
private theorem p6176388089 : Nat.Prime 6176388089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (97, 1), (8387, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p97 (.cons p8387 .nil))))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p6176388107 : Nat.Prime 6176388107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (2791, 1), (5099, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p2791 (.cons p5099 .nil))))) (by decide +kernel)
private theorem row19646 : Covered 19646 19647 :=
  one (certified_pair (j:=19646) (d:=9) p6176388089 p6176388107 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p257375689 : Nat.Prime 257375689 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (1637, 1), (6551, 1)]) (.cons p2 (.cons p3 (.cons p1637 (.cons p6551 .nil)))) (by decide +kernel)
private theorem p6177016537 : Nat.Prime 6177016537 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (257375689, 1)]) (.cons p2 (.cons p3 (.cons p257375689 .nil))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p820321 : Nat.Prime 820321 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p6177017131 : Nat.Prime 6177017131 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (251, 1), (820321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p820321 .nil))))) (by decide +kernel)
private theorem row19647 : Covered 19647 19648 :=
  one (certified_pair (j:=19647) (d:=297) p6177016537 p6177017131 (by decide +kernel))
private theorem p6177645137 : Nat.Prime 6177645137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (179, 1), (277, 1), (599, 1)]) (.cons p2 (.cons p13 (.cons p179 (.cons p277 (.cons p599 .nil))))) (by decide +kernel)
private theorem p89051 : Nat.Prime 89051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p65719639 : Nat.Prime 65719639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (89051, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p89051 .nil)))) (by decide +kernel)
private theorem p6177646067 : Nat.Prime 6177646067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (65719639, 1)]) (.cons p2 (.cons p47 (.cons p65719639 .nil))) (by decide +kernel)
private theorem row19648 : Covered 19648 19649 :=
  one (certified_pair (j:=19648) (d:=465) p6177645137 p6177646067 (by decide +kernel))
private theorem p8221 : Nat.Prime 8221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p230189 : Nat.Prime 230189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (8221, 1)]) (.cons p2 (.cons p7 (.cons p8221 .nil))) (by decide +kernel)
private theorem p6178272761 : Nat.Prime 6178272761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (61, 1), (230189, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 (.cons p230189 .nil))))) (by decide +kernel)
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p18951767 : Nat.Prime 18951767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1907, 1), (4969, 1)]) (.cons p2 (.cons p1907 (.cons p4969 .nil))) (by decide +kernel)
private theorem p6178276043 : Nat.Prime 6178276043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (163, 1), (18951767, 1)]) (.cons p2 (.cons p163 (.cons p18951767 .nil))) (by decide +kernel)
private theorem row19649 : Covered 19649 19650 :=
  one (certified_pair (j:=19649) (d:=1641) p6178272761 p6178276043 (by decide +kernel))
private theorem p114424129 : Nat.Prime 114424129 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 2), (7, 1), (13, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p6178902967 : Nat.Prime 6178902967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (114424129, 1)]) (.cons p2 (.cons p3 (.cons p114424129 .nil))) (by decide +kernel)
private theorem p6178903501 : Nat.Prime 6178903501 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 2), (3, 1), (5, 3), (7, 1), (11, 1), (61, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p61 (.cons p877 .nil))))))) (by decide +kernel)
private theorem row19650 : Covered 19650 19651 :=
  one (certified_pair (j:=19650) (d:=267) p6178902967 p6178903501 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p6179532017 : Nat.Prime 6179532017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (89, 1), (227, 1), (2731, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p227 (.cons p2731 .nil))))) (by decide +kernel)
private theorem p357281 : Nat.Prime 357281 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p3089766089 : Nat.Prime 3089766089 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (47, 1), (357281, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p357281 .nil)))) (by decide +kernel)
private theorem p6179532179 : Nat.Prime 6179532179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3089766089, 1)]) (.cons p2 (.cons p3089766089 .nil)) (by decide +kernel)
private theorem row19651 : Covered 19651 19652 :=
  one (certified_pair (j:=19651) (d:=81) p6179532017 p6179532179 (by decide +kernel))
private theorem p26497 : Nat.Prime 26497 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p9008981 : Nat.Prime 9008981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (26497, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p26497 .nil)))) (by decide +kernel)
private theorem p6180160967 : Nat.Prime 6180160967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 3), (9008981, 1)]) (.cons p2 (.cons p7 (.cons p9008981 .nil))) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p384817 : Nat.Prime 384817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (8017, 1)]) (.cons p2 (.cons p3 (.cons p8017 .nil))) (by decide +kernel)
private theorem p6180161021 : Nat.Prime 6180161021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (73, 1), (384817, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 (.cons p384817 .nil))))) (by decide +kernel)
private theorem row19652 : Covered 19652 19653 :=
  one (certified_pair (j:=19652) (d:=27) p6180160967 p6180161021 (by decide +kernel))
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p201947 : Nat.Prime 201947 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (2729, 1)]) (.cons p2 (.cons p37 (.cons p2729 .nil))) (by decide +kernel)
private theorem p6180789883 : Nat.Prime 6180789883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5101, 1), (201947, 1)]) (.cons p2 (.cons p3 (.cons p5101 (.cons p201947 .nil)))) (by decide +kernel)
private theorem p6180789961 : Nat.Prime 6180789961 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (353, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p353 (.cons p2861 .nil)))))) (by decide +kernel)
private theorem row19653 : Covered 19653 19654 :=
  one (certified_pair (j:=19653) (d:=39) p6180789883 p6180789961 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p617401 : Nat.Prime 617401 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (7, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6181418813 : Nat.Prime 6181418813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2503, 1), (617401, 1)]) (.cons p2 (.cons p2503 (.cons p617401 .nil))) (by decide +kernel)
private theorem p92467 : Nat.Prime 92467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p467 .nil)))) (by decide +kernel)
private theorem p6181418951 : Nat.Prime 6181418951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (191, 1), (92467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p191 (.cons p92467 .nil))))) (by decide +kernel)
private theorem row19654 : Covered 19654 19655 :=
  one (certified_pair (j:=19654) (d:=69) p6181418813 p6181418951 (by decide +kernel))
private theorem p6182047241 : Nat.Prime 6182047241 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (41, 1), (47, 1), (139, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p47 (.cons p139 (.cons p577 .nil)))))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p21347 : Nat.Prime 21347 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (821, 1)]) (.cons p2 (.cons p13 (.cons p821 .nil))) (by decide +kernel)
private theorem p6182048507 : Nat.Prime 6182048507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (7621, 1), (21347, 1)]) (.cons p2 (.cons p19 (.cons p7621 (.cons p21347 .nil)))) (by decide +kernel)
private theorem row19655 : Covered 19655 19656 :=
  one (certified_pair (j:=19655) (d:=633) p6182047241 p6182048507 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1030446031 : Nat.Prime 1030446031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (331, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p331 (.cons p2531 .nil)))))) (by decide +kernel)
private theorem p6182676187 : Nat.Prime 6182676187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1030446031, 1)]) (.cons p2 (.cons p3 (.cons p1030446031 .nil))) (by decide +kernel)
private theorem p14407 : Nat.Prime 14407 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p17881 : Nat.Prime 17881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p6182677609 : Nat.Prime 6182677609 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (14407, 1), (17881, 1)]) (.cons p2 (.cons p3 (.cons p14407 (.cons p17881 .nil)))) (by decide +kernel)
private theorem row19656 : Covered 19656 19657 :=
  one (certified_pair (j:=19656) (d:=711) p6182676187 p6182677609 (by decide +kernel))
private theorem p15497 : Nat.Prime 15497 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (149, 1)]) (.cons p2 (.cons p13 (.cons p149 .nil))) (by decide +kernel)
private theorem p2324551 : Nat.Prime 2324551 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (15497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15497 .nil)))) (by decide +kernel)
private theorem p162718571 : Nat.Prime 162718571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2324551, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2324551 .nil)))) (by decide +kernel)
private theorem p6183305699 : Nat.Prime 6183305699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (162718571, 1)]) (.cons p2 (.cons p19 (.cons p162718571 .nil))) (by decide +kernel)
private theorem p27059 : Nat.Prime 27059 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (163, 1)]) (.cons p2 (.cons p83 (.cons p163 .nil))) (by decide +kernel)
private theorem p6183306209 : Nat.Prime 6183306209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (37, 1), (193, 1), (27059, 1)]) (.cons p2 (.cons p37 (.cons p193 (.cons p27059 .nil)))) (by decide +kernel)
private theorem row19657 : Covered 19657 19658 :=
  one (certified_pair (j:=19657) (d:=255) p6183305699 p6183306209 (by decide +kernel))
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p96623981 : Nat.Prime 96623981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1229, 1), (3931, 1)]) (.cons p2 (.cons p5 (.cons p1229 (.cons p3931 .nil)))) (by decide +kernel)
private theorem p193247963 : Nat.Prime 193247963 :=
  certified_prime (a:=2) (f:=[(2, 1), (96623981, 1)]) (.cons p2 (.cons p96623981 .nil)) (by decide +kernel)
private theorem p6183934817 : Nat.Prime 6183934817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (193247963, 1)]) (.cons p2 (.cons p193247963 .nil)) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p6183935267 : Nat.Prime 6183935267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (73, 1), (1187, 1), (2099, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p1187 (.cons p2099 .nil))))) (by decide +kernel)
private theorem row19658 : Covered 19658 19659 :=
  one (certified_pair (j:=19658) (d:=225) p6183934817 p6183935267 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p37619 : Nat.Prime 37619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2687, 1)]) (.cons p2 (.cons p7 (.cons p2687 .nil))) (by decide +kernel)
private theorem p6184563601 : Nat.Prime 6184563601 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (137, 1), (37619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p37619 .nil))))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p1197167 : Nat.Prime 1197167 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (7577, 1)]) (.cons p2 (.cons p79 (.cons p7577 .nil))) (by decide +kernel)
private theorem p6184564723 : Nat.Prime 6184564723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (1197167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p1197167 .nil))))) (by decide +kernel)
private theorem row19659 : Covered 19659 19660 :=
  one (certified_pair (j:=19659) (d:=561) p6184563601 p6184564723 (by decide +kernel))
private theorem p626539 : Nat.Prime 626539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (863, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p863 .nil)))) (by decide +kernel)
private theorem p773149127 : Nat.Prime 773149127 :=
  certified_prime (a:=5) (f:=[(2, 1), (617, 1), (626539, 1)]) (.cons p2 (.cons p617 (.cons p626539 .nil))) (by decide +kernel)
private theorem p6185193017 : Nat.Prime 6185193017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (773149127, 1)]) (.cons p2 (.cons p773149127 .nil)) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p132701 : Nat.Prime 132701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1327, 1)]) (.cons p2 (.cons p5 (.cons p1327 .nil))) (by decide +kernel)
private theorem p6185193611 : Nat.Prime 6185193611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (79, 1), (132701, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p79 (.cons p132701 .nil))))) (by decide +kernel)
private theorem row19660 : Covered 19660 19661 :=
  one (certified_pair (j:=19660) (d:=297) p6185193017 p6185193611 (by decide +kernel))
private theorem p81392401 : Nat.Prime 81392401 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 2), (23, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p983 .nil))))) (by decide +kernel)
private theorem p6185822477 : Nat.Prime 6185822477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (81392401, 1)]) (.cons p2 (.cons p19 (.cons p81392401 .nil))) (by decide +kernel)
private theorem p2560357 : Nat.Prime 2560357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (151, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1546455629 : Nat.Prime 1546455629 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (2560357, 1)]) (.cons p2 (.cons p151 (.cons p2560357 .nil))) (by decide +kernel)
private theorem p3092911259 : Nat.Prime 3092911259 :=
  certified_prime (a:=2) (f:=[(2, 1), (1546455629, 1)]) (.cons p2 (.cons p1546455629 .nil)) (by decide +kernel)
private theorem p6185822519 : Nat.Prime 6185822519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3092911259, 1)]) (.cons p2 (.cons p3092911259 .nil)) (by decide +kernel)
private theorem row19661 : Covered 19661 19662 :=
  one (certified_pair (j:=19661) (d:=21) p6185822477 p6185822519 (by decide +kernel))
private theorem p28640977 : Nat.Prime 28640977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (79, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p79 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p114563909 : Nat.Prime 114563909 :=
  certified_prime (a:=2) (f:=[(2, 2), (28640977, 1)]) (.cons p2 (.cons p28640977 .nil)) (by decide +kernel)
private theorem p6186451087 : Nat.Prime 6186451087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (114563909, 1)]) (.cons p2 (.cons p3 (.cons p114563909 .nil))) (by decide +kernel)
private theorem p1257409 : Nat.Prime 1257409 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p103107539 : Nat.Prime 103107539 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (1257409, 1)]) (.cons p2 (.cons p41 (.cons p1257409 .nil))) (by decide +kernel)
private theorem p6186452341 : Nat.Prime 6186452341 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (103107539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103107539 .nil)))) (by decide +kernel)
private theorem row19662 : Covered 19662 19663 :=
  one (certified_pair (j:=19662) (d:=627) p6186451087 p6186452341 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p59863 : Nat.Prime 59863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p907 .nil)))) (by decide +kernel)
private theorem p6187080503 : Nat.Prime 6187080503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (1667, 1), (59863, 1)]) (.cons p2 (.cons p31 (.cons p1667 (.cons p59863 .nil)))) (by decide +kernel)
private theorem p14173 : Nat.Prime 14173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p1181 .nil))) (by decide +kernel)
private theorem p6187081421 : Nat.Prime 6187081421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (23, 1), (73, 1), (14173, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p73 (.cons p14173 .nil)))))) (by decide +kernel)
private theorem row19663 : Covered 19663 19664 :=
  one (certified_pair (j:=19663) (d:=459) p6187080503 p6187081421 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p39191 : Nat.Prime 39191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3919, 1)]) (.cons p2 (.cons p5 (.cons p3919 .nil))) (by decide +kernel)
private theorem p6187710227 : Nat.Prime 6187710227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (89, 1), (887, 1), (39191, 1)]) (.cons p2 (.cons p89 (.cons p887 (.cons p39191 .nil)))) (by decide +kernel)
private theorem p6187710257 : Nat.Prime 6187710257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (109, 1), (127, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p109 (.cons p127 (.cons p307 .nil)))))) (by decide +kernel)
private theorem row19664 : Covered 19664 19665 :=
  one (certified_pair (j:=19664) (d:=15) p6187710227 p6187710257 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p6188339089 : Nat.Prime 6188339089 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 5), (337, 1), (4723, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p4723 .nil)))) (by decide +kernel)
private theorem p37501 : Nat.Prime 37501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 5)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6188340019 : Nat.Prime 6188340019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (3929, 1), (37501, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3929 (.cons p37501 .nil))))) (by decide +kernel)
private theorem row19665 : Covered 19665 19666 :=
  one (certified_pair (j:=19665) (d:=465) p6188339089 p6188340019 (by decide +kernel))
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p136393 : Nat.Prime 136393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5683, 1)]) (.cons p2 (.cons p3 (.cons p5683 .nil))) (by decide +kernel)
private theorem p6188968769 : Nat.Prime 6188968769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (709, 1), (136393, 1)]) (.cons p2 (.cons p709 (.cons p136393 .nil))) (by decide +kernel)
private theorem p1074847 : Nat.Prime 1074847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (359, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p499 .nil)))) (by decide +kernel)
private theorem p6188969027 : Nat.Prime 6188969027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2879, 1), (1074847, 1)]) (.cons p2 (.cons p2879 (.cons p1074847 .nil))) (by decide +kernel)
private theorem row19666 : Covered 19666 19667 :=
  one (certified_pair (j:=19666) (d:=129) p6188968769 p6188969027 (by decide +kernel))
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p78041 : Nat.Prime 78041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1951, 1)]) (.cons p2 (.cons p5 (.cons p1951 .nil))) (by decide +kernel)
private theorem p624329 : Nat.Prime 624329 :=
  certified_prime (a:=3) (f:=[(2, 3), (78041, 1)]) (.cons p2 (.cons p78041 .nil)) (by decide +kernel)
private theorem p6189597707 : Nat.Prime 6189597707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4957, 1), (624329, 1)]) (.cons p2 (.cons p4957 (.cons p624329 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p98123 : Nat.Prime 98123 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (691, 1)]) (.cons p2 (.cons p71 (.cons p691 .nil))) (by decide +kernel)
private theorem p6189598841 : Nat.Prime 6189598841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (83, 1), (98123, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p83 (.cons p98123 .nil))))) (by decide +kernel)
private theorem row19667 : Covered 19667 19668 :=
  one (certified_pair (j:=19667) (d:=567) p6189597707 p6189598841 (by decide +kernel))
private theorem p342077 : Nat.Prime 342077 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (643, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p643 .nil)))) (by decide +kernel)
private theorem p8894003 : Nat.Prime 8894003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (342077, 1)]) (.cons p2 (.cons p13 (.cons p342077 .nil))) (by decide +kernel)
private theorem p17788007 : Nat.Prime 17788007 :=
  certified_prime (a:=5) (f:=[(2, 1), (8894003, 1)]) (.cons p2 (.cons p8894003 .nil)) (by decide +kernel)
private theorem p6190226437 : Nat.Prime 6190226437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (17788007, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p17788007 .nil)))) (by decide +kernel)
private theorem p184003 : Nat.Prime 184003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p337 .nil))))) (by decide +kernel)
private theorem p6190228927 : Nat.Prime 6190228927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (89, 1), (184003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p184003 .nil))))) (by decide +kernel)
private theorem row19668 : Covered 19668 19669 :=
  one (certified_pair (j:=19668) (d:=1245) p6190226437 p6190228927 (by decide +kernel))
private theorem p55633 : Nat.Prime 55633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 .nil)))) (by decide +kernel)
private theorem p556331 : Nat.Prime 556331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (55633, 1)]) (.cons p2 (.cons p5 (.cons p55633 .nil))) (by decide +kernel)
private theorem p1112663 : Nat.Prime 1112663 :=
  certified_prime (a:=5) (f:=[(2, 1), (556331, 1)]) (.cons p2 (.cons p556331 .nil)) (by decide +kernel)
private theorem p6190856933 : Nat.Prime 6190856933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (107, 1), (1112663, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p1112663 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p5116411 : Nat.Prime 5116411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4373 .nil))))) (by decide +kernel)
private theorem p6190857311 : Nat.Prime 6190857311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (5116411, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5116411 .nil)))) (by decide +kernel)
private theorem row19669 : Covered 19669 19670 :=
  one (certified_pair (j:=19669) (d:=189) p6190856933 p6190857311 (by decide +kernel))
private theorem p77681 : Nat.Prime 77681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p971 .nil))) (by decide +kernel)
private theorem p75505933 : Nat.Prime 75505933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (77681, 1)]) (.cons p2 (.cons p3 (.cons p77681 .nil))) (by decide +kernel)
private theorem p6191486507 : Nat.Prime 6191486507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (75505933, 1)]) (.cons p2 (.cons p41 (.cons p75505933 .nil))) (by decide +kernel)
private theorem p21841 : Nat.Prime 21841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p6191486681 : Nat.Prime 6191486681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (373, 1), (21841, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p373 (.cons p21841 .nil))))) (by decide +kernel)
private theorem row19670 : Covered 19670 19671 :=
  one (certified_pair (j:=19670) (d:=87) p6191486507 p6191486681 (by decide +kernel))
private theorem p10093 : Nat.Prime 10093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p102251 : Nat.Prime 102251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p6192116059 : Nat.Prime 6192116059 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (10093, 1), (102251, 1)]) (.cons p2 (.cons p3 (.cons p10093 (.cons p102251 .nil)))) (by decide +kernel)
private theorem p627749 : Nat.Prime 627749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (1297, 1)]) (.cons p2 (.cons p11 (.cons p1297 .nil))) (by decide +kernel)
private theorem p6192116137 : Nat.Prime 6192116137 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (137, 1), (627749, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p627749 .nil)))) (by decide +kernel)
private theorem row19671 : Covered 19671 19672 :=
  one (certified_pair (j:=19671) (d:=39) p6192116059 p6192116137 (by decide +kernel))
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p6192745451 : Nat.Prime 6192745451 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (149, 1), (293, 1), (2837, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p293 (.cons p2837 .nil))))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p134789 : Nat.Prime 134789 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (1087, 1)]) (.cons p2 (.cons p31 (.cons p1087 .nil))) (by decide +kernel)
private theorem p6192745817 : Nat.Prime 6192745817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5743, 1), (134789, 1)]) (.cons p2 (.cons p5743 (.cons p134789 .nil))) (by decide +kernel)
private theorem row19672 : Covered 19672 19673 :=
  one (certified_pair (j:=19672) (d:=183) p6192745451 p6192745817 (by decide +kernel))
private theorem p23820673 : Nat.Prime 23820673 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (17, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p89 .nil))))) (by decide +kernel)
private theorem p3096687491 : Nat.Prime 3096687491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (23820673, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23820673 .nil)))) (by decide +kernel)
private theorem p6193374983 : Nat.Prime 6193374983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3096687491, 1)]) (.cons p2 (.cons p3096687491 .nil)) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p6193375421 : Nat.Prime 6193375421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (797, 1), (7331, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p797 (.cons p7331 .nil))))) (by decide +kernel)
private theorem row19673 : Covered 19673 19674 :=
  one (certified_pair (j:=19673) (d:=219) p6193374983 p6193375421 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p6194004001 : Nat.Prime 6194004001 :=
  certified_prime_with_fuel (fuel:=33) (a:=28) (f:=[(2, 5), (3, 1), (5, 3), (53, 1), (9739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p9739 .nil))))) (by decide +kernel)
private theorem p191173 : Nat.Prime 191173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p179 .nil)))) (by decide +kernel)
private theorem p17205571 : Nat.Prime 17205571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (191173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191173 .nil)))) (by decide +kernel)
private theorem p172055711 : Nat.Prime 172055711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17205571, 1)]) (.cons p2 (.cons p5 (.cons p17205571 .nil))) (by decide +kernel)
private theorem p1032334267 : Nat.Prime 1032334267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (172055711, 1)]) (.cons p2 (.cons p3 (.cons p172055711 .nil))) (by decide +kernel)
private theorem p6194005603 : Nat.Prime 6194005603 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1032334267, 1)]) (.cons p2 (.cons p3 (.cons p1032334267 .nil))) (by decide +kernel)
private theorem row19674 : Covered 19674 19675 :=
  one (certified_pair (j:=19674) (d:=801) p6194004001 p6194005603 (by decide +kernel))
private theorem p120293 : Nat.Prime 120293 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p240587 : Nat.Prime 240587 :=
  certified_prime (a:=2) (f:=[(2, 1), (120293, 1)]) (.cons p2 (.cons p120293 .nil)) (by decide +kernel)
private theorem p6194634077 : Nat.Prime 6194634077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (157, 1), (240587, 1)]) (.cons p2 (.cons p41 (.cons p157 (.cons p240587 .nil)))) (by decide +kernel)
private theorem p6194634791 : Nat.Prime 6194634791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (59, 1), (61, 1), (9059, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p59 (.cons p61 (.cons p9059 .nil)))))) (by decide +kernel)
private theorem row19675 : Covered 19675 19676 :=
  one (certified_pair (j:=19675) (d:=357) p6194634077 p6194634791 (by decide +kernel))
private theorem p6647279 : Nat.Prime 6647279 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (467, 1), (647, 1)]) (.cons p2 (.cons p11 (.cons p467 (.cons p647 .nil)))) (by decide +kernel)
private theorem p6195264029 : Nat.Prime 6195264029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (233, 1), (6647279, 1)]) (.cons p2 (.cons p233 (.cons p6647279 .nil))) (by decide +kernel)
private theorem p34039913 : Nat.Prime 34039913 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1), (3301, 1)]) (.cons p2 (.cons p1289 (.cons p3301 .nil))) (by decide +kernel)
private theorem p6195264167 : Nat.Prime 6195264167 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (34039913, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p34039913 .nil)))) (by decide +kernel)
private theorem row19676 : Covered 19676 19677 :=
  one (certified_pair (j:=19676) (d:=69) p6195264029 p6195264167 (by decide +kernel))
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p836153 : Nat.Prime 836153 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (5501, 1)]) (.cons p2 (.cons p19 (.cons p5501 .nil))) (by decide +kernel)
private theorem p6195893731 : Nat.Prime 6195893731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1), (836153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p836153 .nil)))))) (by decide +kernel)
private theorem p24709 : Nat.Prime 24709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 .nil)))) (by decide +kernel)
private theorem p98837 : Nat.Prime 98837 :=
  certified_prime (a:=2) (f:=[(2, 2), (24709, 1)]) (.cons p2 (.cons p24709 .nil)) (by decide +kernel)
private theorem p6195893857 : Nat.Prime 6195893857 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (653, 1), (98837, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p98837 .nil)))) (by decide +kernel)
private theorem row19677 : Covered 19677 19678 :=
  one (certified_pair (j:=19677) (d:=63) p6195893731 p6195893857 (by decide +kernel))
private theorem p171023 : Nat.Prime 171023 :=
  certified_prime (a:=5) (f:=[(2, 1), (233, 1), (367, 1)]) (.cons p2 (.cons p233 (.cons p367 .nil))) (by decide +kernel)
private theorem p342047 : Nat.Prime 342047 :=
  certified_prime (a:=5) (f:=[(2, 1), (171023, 1)]) (.cons p2 (.cons p171023 .nil)) (by decide +kernel)
private theorem p6196523453 : Nat.Prime 6196523453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (647, 1), (342047, 1)]) (.cons p2 (.cons p7 (.cons p647 (.cons p342047 .nil)))) (by decide +kernel)
private theorem p619652359 : Nat.Prime 619652359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 2), (19, 1), (71, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p71 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p6196523591 : Nat.Prime 6196523591 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (619652359, 1)]) (.cons p2 (.cons p5 (.cons p619652359 .nil))) (by decide +kernel)
private theorem row19678 : Covered 19678 19679 :=
  one (certified_pair (j:=19678) (d:=69) p6196523453 p6196523591 (by decide +kernel))
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p6197153111 : Nat.Prime 6197153111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (197, 1), (941, 1), (3343, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p941 (.cons p3343 .nil))))) (by decide +kernel)
private theorem p152429 : Nat.Prime 152429 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (719, 1)]) (.cons p2 (.cons p53 (.cons p719 .nil))) (by decide +kernel)
private theorem p221326909 : Nat.Prime 221326909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (152429, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p152429 .nil)))) (by decide +kernel)
private theorem p6197153453 : Nat.Prime 6197153453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (221326909, 1)]) (.cons p2 (.cons p7 (.cons p221326909 .nil))) (by decide +kernel)
private theorem row19679 : Covered 19679 19680 :=
  one (certified_pair (j:=19679) (d:=171) p6197153111 p6197153453 (by decide +kernel))
private theorem p35407 : Nat.Prime 35407 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 .nil)))) (by decide +kernel)
private theorem p6197782909 : Nat.Prime 6197782909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (503, 1), (35407, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p503 (.cons p35407 .nil))))) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p304979 : Nat.Prime 304979 :=
  certified_prime (a:=6) (f:=[(2, 1), (31, 1), (4919, 1)]) (.cons p2 (.cons p31 (.cons p4919 .nil))) (by decide +kernel)
private theorem p6197783239 : Nat.Prime 6197783239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (1129, 1), (304979, 1)]) (.cons p2 (.cons p3 (.cons p1129 (.cons p304979 .nil)))) (by decide +kernel)
private theorem row19680 : Covered 19680 19681 :=
  one (certified_pair (j:=19680) (d:=165) p6197782909 p6197783239 (by decide +kernel))
private theorem p12109 : Nat.Prime 12109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p1009 .nil))) (by decide +kernel)
private theorem p48437 : Nat.Prime 48437 :=
  certified_prime (a:=2) (f:=[(2, 2), (12109, 1)]) (.cons p2 (.cons p12109 .nil)) (by decide +kernel)
private theorem p290623 : Nat.Prime 290623 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (48437, 1)]) (.cons p2 (.cons p3 (.cons p48437 .nil))) (by decide +kernel)
private theorem p1162493 : Nat.Prime 1162493 :=
  certified_prime (a:=2) (f:=[(2, 2), (290623, 1)]) (.cons p2 (.cons p290623 .nil)) (by decide +kernel)
private theorem p72074567 : Nat.Prime 72074567 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (1162493, 1)]) (.cons p2 (.cons p31 (.cons p1162493 .nil))) (by decide +kernel)
private theorem p6198412763 : Nat.Prime 6198412763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (72074567, 1)]) (.cons p2 (.cons p43 (.cons p72074567 .nil))) (by decide +kernel)
private theorem p26423 : Nat.Prime 26423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1201, 1)]) (.cons p2 (.cons p11 (.cons p1201 .nil))) (by decide +kernel)
private theorem p6198413033 : Nat.Prime 6198413033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (71, 1), (26423, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p71 (.cons p26423 .nil))))) (by decide +kernel)
private theorem row19681 : Covered 19681 19682 :=
  one (certified_pair (j:=19681) (d:=135) p6198412763 p6198413033 (by decide +kernel))
private theorem p67380899 : Nat.Prime 67380899 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (73, 1), (131, 1), (271, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p131 (.cons p271 .nil))))) (by decide +kernel)
private theorem p6199042709 : Nat.Prime 6199042709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (67380899, 1)]) (.cons p2 (.cons p23 (.cons p67380899 .nil))) (by decide +kernel)
private theorem p93979 : Nat.Prime 93979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p227 .nil)))) (by decide +kernel)
private theorem p6199042799 : Nat.Prime 6199042799 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (13, 1), (43, 1), (59, 1), (93979, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p59 (.cons p93979 .nil))))) (by decide +kernel)
private theorem row19682 : Covered 19682 19683 :=
  one (certified_pair (j:=19682) (d:=45) p6199042709 p6199042799 (by decide +kernel))
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p68885249 : Nat.Prime 68885249 :=
  certified_prime (a:=3) (f:=[(2, 8), (41, 1), (6563, 1)]) (.cons p2 (.cons p41 (.cons p6563 .nil))) (by decide +kernel)
private theorem p6199672411 : Nat.Prime 6199672411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (68885249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p68885249 .nil)))) (by decide +kernel)
private theorem p8467 : Nat.Prime 8467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p30509 : Nat.Prime 30509 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (263, 1)]) (.cons p2 (.cons p29 (.cons p263 .nil))) (by decide +kernel)
private theorem p6199672873 : Nat.Prime 6199672873 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 1), (8467, 1), (30509, 1)]) (.cons p2 (.cons p3 (.cons p8467 (.cons p30509 .nil)))) (by decide +kernel)
private theorem row19683 : Covered 19683 19684 :=
  one (certified_pair (j:=19683) (d:=231) p6199672411 p6199672873 (by decide +kernel))
private theorem p6200302331 : Nat.Prime 6200302331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (103, 1), (257, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p103 (.cons p257 (.cons p397 .nil)))))) (by decide +kernel)
private theorem p6200302793 : Nat.Prime 6200302793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (907, 1), (18181, 1)]) (.cons p2 (.cons p47 (.cons p907 (.cons p18181 .nil)))) (by decide +kernel)
private theorem row19684 : Covered 19684 19685 :=
  one (certified_pair (j:=19684) (d:=231) p6200302331 p6200302793 (by decide +kernel))
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p13229 : Nat.Prime 13229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3307, 1)]) (.cons p2 (.cons p3307 .nil)) (by decide +kernel)
private theorem p26459 : Nat.Prime 26459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13229, 1)]) (.cons p2 (.cons p13229 .nil)) (by decide +kernel)
private theorem p7143931 : Nat.Prime 7143931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (26459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p26459 .nil)))) (by decide +kernel)
private theorem p6200932109 : Nat.Prime 6200932109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (7143931, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p7143931 .nil)))) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p218143 : Nat.Prime 218143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (12119, 1)]) (.cons p2 (.cons p3 (.cons p12119 .nil))) (by decide +kernel)
private theorem p6200932919 : Nat.Prime 6200932919 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (61, 1), (233, 1), (218143, 1)]) (.cons p2 (.cons p61 (.cons p233 (.cons p218143 .nil)))) (by decide +kernel)
private theorem row19685 : Covered 19685 19686 :=
  one (certified_pair (j:=19685) (d:=405) p6200932109 p6200932919 (by decide +kernel))
private theorem p172265623 : Nat.Prime 172265623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (47, 1), (421, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p421 (.cons p1451 .nil))))) (by decide +kernel)
private theorem p6201562429 : Nat.Prime 6201562429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (172265623, 1)]) (.cons p2 (.cons p3 (.cons p172265623 .nil))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p6201562567 : Nat.Prime 6201562567 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (1301, 1), (2749, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1301 (.cons p2749 .nil))))) (by decide +kernel)
private theorem row19686 : Covered 19686 19687 :=
  one (certified_pair (j:=19686) (d:=69) p6201562429 p6201562567 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6202192001 : Nat.Prime 6202192001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (5, 3), (439, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p439 (.cons p883 .nil)))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p20537063 : Nat.Prime 20537063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (19, 1), (5939, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p5939 .nil))))) (by decide +kernel)
private theorem p6202193027 : Nat.Prime 6202193027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (151, 1), (20537063, 1)]) (.cons p2 (.cons p151 (.cons p20537063 .nil))) (by decide +kernel)
private theorem row19687 : Covered 19687 19688 :=
  one (certified_pair (j:=19687) (d:=513) p6202192001 p6202193027 (by decide +kernel))
private theorem p22152937 : Nat.Prime 22152937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (19, 1), (37, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p37 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p6202822361 : Nat.Prime 6202822361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (22152937, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22152937 .nil)))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p50651 : Nat.Prime 50651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1013, 1)]) (.cons p2 (.cons p5 (.cons p1013 .nil))) (by decide +kernel)
private theorem p61231 : Nat.Prime 61231 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p157 .nil))))) (by decide +kernel)
private theorem p6202822763 : Nat.Prime 6202822763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (50651, 1), (61231, 1)]) (.cons p2 (.cons p50651 (.cons p61231 .nil))) (by decide +kernel)
private theorem row19688 : Covered 19688 19689 :=
  one (certified_pair (j:=19688) (d:=201) p6202822361 p6202822763 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1184317 : Nat.Prime 1184317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p613 .nil))))) (by decide +kernel)
private theorem p6203452447 : Nat.Prime 6203452447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (97, 1), (1184317, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1184317 .nil)))) (by decide +kernel)
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p73850629 : Nat.Prime 73850629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (487, 1), (12637, 1)]) (.cons p2 (.cons p3 (.cons p487 (.cons p12637 .nil)))) (by decide +kernel)
private theorem p6203452837 : Nat.Prime 6203452837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (73850629, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73850629 .nil)))) (by decide +kernel)
private theorem row19689 : Covered 19689 19690 :=
  one (certified_pair (j:=19689) (d:=195) p6203452447 p6203452837 (by decide +kernel))
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p6204082481 : Nat.Prime 6204082481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (53, 1), (503, 1), (2909, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p503 (.cons p2909 .nil))))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p464447 : Nat.Prime 464447 :=
  certified_prime (a:=5) (f:=[(2, 1), (181, 1), (1283, 1)]) (.cons p2 (.cons p181 (.cons p1283 .nil))) (by decide +kernel)
private theorem p6204083027 : Nat.Prime 6204083027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (6679, 1), (464447, 1)]) (.cons p2 (.cons p6679 (.cons p464447 .nil))) (by decide +kernel)
private theorem row19690 : Covered 19690 19691 :=
  one (certified_pair (j:=19690) (d:=273) p6204082481 p6204083027 (by decide +kernel))
private theorem p22319111 : Nat.Prime 22319111 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (59, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p59 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p6204712859 : Nat.Prime 6204712859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (139, 1), (22319111, 1)]) (.cons p2 (.cons p139 (.cons p22319111 .nil))) (by decide +kernel)
private theorem p27437 : Nat.Prime 27437 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 3)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p775589117 : Nat.Prime 775589117 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (191, 1), (27437, 1)]) (.cons p2 (.cons p37 (.cons p191 (.cons p27437 .nil)))) (by decide +kernel)
private theorem p6204712937 : Nat.Prime 6204712937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (775589117, 1)]) (.cons p2 (.cons p775589117 .nil)) (by decide +kernel)
private theorem row19691 : Covered 19691 19692 :=
  one (certified_pair (j:=19691) (d:=39) p6204712859 p6204712937 (by decide +kernel))
private theorem p6205343041 : Nat.Prime 6205343041 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 6), (3, 3), (5, 1), (13, 1), (101, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p101 (.cons p547 .nil)))))) (by decide +kernel)
private theorem p25759 : Nat.Prime 25759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p1034223851 : Nat.Prime 1034223851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (73, 1), (25759, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 (.cons p25759 .nil))))) (by decide +kernel)
private theorem p6205343107 : Nat.Prime 6205343107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1034223851, 1)]) (.cons p2 (.cons p3 (.cons p1034223851 .nil))) (by decide +kernel)
private theorem row19692 : Covered 19692 19693 :=
  one (certified_pair (j:=19692) (d:=33) p6205343041 p6205343107 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p85931 : Nat.Prime 85931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p661 .nil)))) (by decide +kernel)
private theorem p171863 : Nat.Prime 171863 :=
  certified_prime (a:=5) (f:=[(2, 1), (85931, 1)]) (.cons p2 (.cons p85931 .nil)) (by decide +kernel)
private theorem p6205972931 : Nat.Prime 6205972931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (157, 1), (171863, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p157 (.cons p171863 .nil))))) (by decide +kernel)
private theorem p6060521 : Nat.Prime 6060521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p48484169 : Nat.Prime 48484169 :=
  certified_prime (a:=3) (f:=[(2, 3), (6060521, 1)]) (.cons p2 (.cons p6060521 .nil)) (by decide +kernel)
private theorem p6205973633 : Nat.Prime 6205973633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (48484169, 1)]) (.cons p2 (.cons p48484169 .nil)) (by decide +kernel)
private theorem row19693 : Covered 19693 19694 :=
  one (certified_pair (j:=19693) (d:=351) p6205972931 p6205973633 (by decide +kernel))
private theorem p3319039 : Nat.Prime 3319039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (23, 1), (8017, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p8017 .nil)))) (by decide +kernel)
private theorem p6206602931 : Nat.Prime 6206602931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (3319039, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p3319039 .nil))))) (by decide +kernel)
private theorem p18253 : Nat.Prime 18253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p387912757 : Nat.Prime 387912757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (23, 1), (18253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p18253 .nil)))))) (by decide +kernel)
private theorem p6206604113 : Nat.Prime 6206604113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (387912757, 1)]) (.cons p2 (.cons p387912757 .nil)) (by decide +kernel)
private theorem row19694 : Covered 19694 19695 :=
  one (certified_pair (j:=19694) (d:=591) p6206602931 p6206604113 (by decide +kernel))
private theorem p5096251 : Nat.Prime 5096251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 4), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p6207233719 : Nat.Prime 6207233719 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (5096251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p5096251 .nil))))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6207233869 : Nat.Prime 6207233869 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (17, 1), (41, 1), (43, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p41 (.cons p43 (.cons p523 .nil))))))) (by decide +kernel)
private theorem row19695 : Covered 19695 19696 :=
  one (certified_pair (j:=19695) (d:=75) p6207233719 p6207233869 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p206077 : Nat.Prime 206077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p6207863549 : Nat.Prime 6207863549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (443, 1), (206077, 1)]) (.cons p2 (.cons p17 (.cons p443 (.cons p206077 .nil)))) (by decide +kernel)
private theorem p30223 : Nat.Prime 30223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p102701 : Nat.Prime 102701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6207864647 : Nat.Prime 6207864647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (30223, 1), (102701, 1)]) (.cons p2 (.cons p30223 (.cons p102701 .nil))) (by decide +kernel)
private theorem row19696 : Covered 19696 19697 :=
  one (certified_pair (j:=19696) (d:=549) p6207863549 p6207864647 (by decide +kernel))
private theorem p1157869 : Nat.Prime 1157869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p151 .nil)))) (by decide +kernel)
private theorem p6208493579 : Nat.Prime 6208493579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (383, 1), (1157869, 1)]) (.cons p2 (.cons p7 (.cons p383 (.cons p1157869 .nil)))) (by decide +kernel)
private theorem p249217 : Nat.Prime 249217 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p4485907 : Nat.Prime 4485907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (249217, 1)]) (.cons p2 (.cons p3 (.cons p249217 .nil))) (by decide +kernel)
private theorem p6208495289 : Nat.Prime 6208495289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (173, 1), (4485907, 1)]) (.cons p2 (.cons p173 (.cons p4485907 .nil))) (by decide +kernel)
private theorem row19697 : Covered 19697 19698 :=
  one (certified_pair (j:=19697) (d:=855) p6208493579 p6208495289 (by decide +kernel))
private theorem p206970817 : Nat.Prime 206970817 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13, 1), (101, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 (.cons p821 .nil))))) (by decide +kernel)
private theorem p6209124511 : Nat.Prime 6209124511 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (206970817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p206970817 .nil)))) (by decide +kernel)
private theorem p93941 : Nat.Prime 93941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p61 .nil))))) (by decide +kernel)
private theorem p9581983 : Nat.Prime 9581983 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (93941, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p93941 .nil)))) (by decide +kernel)
private theorem p57491899 : Nat.Prime 57491899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9581983, 1)]) (.cons p2 (.cons p3 (.cons p9581983 .nil))) (by decide +kernel)
private theorem p6209125093 : Nat.Prime 6209125093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (57491899, 1)]) (.cons p2 (.cons p3 (.cons p57491899 .nil))) (by decide +kernel)
private theorem row19698 : Covered 19698 19699 :=
  one (certified_pair (j:=19698) (d:=291) p6209124511 p6209125093 (by decide +kernel))
private theorem p110063 : Nat.Prime 110063 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (487, 1)]) (.cons p2 (.cons p113 (.cons p487 .nil))) (by decide +kernel)
private theorem p6209754461 : Nat.Prime 6209754461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (31, 1), (110063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p31 (.cons p110063 .nil)))))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p6209755943 : Nat.Prime 6209755943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 2), (41, 1), (109, 1), (4111, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p109 (.cons p4111 .nil))))) (by decide +kernel)
private theorem row19699 : Covered 19699 19700 :=
  one (certified_pair (j:=19699) (d:=741) p6209754461 p6209755943 (by decide +kernel))
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p35923 : Nat.Prime 35923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5987, 1)]) (.cons p2 (.cons p3 (.cons p5987 .nil))) (by decide +kernel)
private theorem p359231 : Nat.Prime 359231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (35923, 1)]) (.cons p2 (.cons p5 (.cons p35923 .nil))) (by decide +kernel)
private theorem p6210385529 : Nat.Prime 6210385529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (2161, 1), (359231, 1)]) (.cons p2 (.cons p2161 (.cons p359231 .nil))) (by decide +kernel)
private theorem p19050263 : Nat.Prime 19050263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (103, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p103 (.cons p1201 .nil))))) (by decide +kernel)
private theorem p6210385739 : Nat.Prime 6210385739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (163, 1), (19050263, 1)]) (.cons p2 (.cons p163 (.cons p19050263 .nil))) (by decide +kernel)
private theorem row19700 : Covered 19700 19701 :=
  one (certified_pair (j:=19700) (d:=105) p6210385529 p6210385739 (by decide +kernel))
private theorem p96259 : Nat.Prime 96259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p263 .nil)))) (by decide +kernel)
private theorem p6211015717 : Nat.Prime 6211015717 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (283, 1), (96259, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p283 (.cons p96259 .nil))))) (by decide +kernel)
private theorem p133691 : Nat.Prime 133691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p461 .nil)))) (by decide +kernel)
private theorem p6211016479 : Nat.Prime 6211016479 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (89, 1), (133691, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p89 (.cons p133691 .nil))))) (by decide +kernel)
private theorem row19701 : Covered 19701 19702 :=
  one (certified_pair (j:=19701) (d:=381) p6211015717 p6211016479 (by decide +kernel))
private theorem p23197 : Nat.Prime 23197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p1933 .nil))) (by decide +kernel)
private theorem p6211646267 : Nat.Prime 6211646267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (617, 1), (23197, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p617 (.cons p23197 .nil))))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p155291173 : Nat.Prime 155291173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (293, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p293 (.cons p1523 .nil))))) (by decide +kernel)
private theorem p6211646921 : Nat.Prime 6211646921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (155291173, 1)]) (.cons p2 (.cons p5 (.cons p155291173 .nil))) (by decide +kernel)
private theorem row19702 : Covered 19702 19703 :=
  one (certified_pair (j:=19702) (d:=327) p6211646267 p6211646921 (by decide +kernel))
private theorem p6212276897 : Nat.Prime 6212276897 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (7, 1), (89, 1), (317, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p317 (.cons p983 .nil))))) (by decide +kernel)
private theorem p8863 : Nat.Prime 8863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p265891 : Nat.Prime 265891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (8863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8863 .nil)))) (by decide +kernel)
private theorem p282376243 : Nat.Prime 282376243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (265891, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p265891 .nil)))) (by decide +kernel)
private theorem p6212277347 : Nat.Prime 6212277347 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (282376243, 1)]) (.cons p2 (.cons p11 (.cons p282376243 .nil))) (by decide +kernel)
private theorem row19703 : Covered 19703 19704 :=
  one (certified_pair (j:=19703) (d:=225) p6212276897 p6212277347 (by decide +kernel))
private theorem p95789 : Nat.Prime 95789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p311 .nil)))) (by decide +kernel)
private theorem p191579 : Nat.Prime 191579 :=
  certified_prime (a:=2) (f:=[(2, 1), (95789, 1)]) (.cons p2 (.cons p95789 .nil)) (by decide +kernel)
private theorem p6212906971 : Nat.Prime 6212906971 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (47, 1), (191579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p47 (.cons p191579 .nil)))))) (by decide +kernel)
private theorem p54419 : Nat.Prime 54419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 2), (23, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6212908393 : Nat.Prime 6212908393 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (67, 1), (71, 1), (54419, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p71 (.cons p54419 .nil))))) (by decide +kernel)
private theorem row19704 : Covered 19704 19705 :=
  one (certified_pair (j:=19704) (d:=711) p6212906971 p6212908393 (by decide +kernel))
private theorem p115057 : Nat.Prime 115057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6213538229 : Nat.Prime 6213538229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (587, 1), (115057, 1)]) (.cons p2 (.cons p23 (.cons p587 (.cons p115057 .nil)))) (by decide +kernel)
private theorem p484751 : Nat.Prime 484751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p6213538319 : Nat.Prime 6213538319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (17, 1), (29, 1), (484751, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p484751 .nil))))) (by decide +kernel)
private theorem row19705 : Covered 19705 19706 :=
  one (certified_pair (j:=19705) (d:=45) p6213538229 p6213538319 (by decide +kernel))
private theorem p144341 : Nat.Prime 144341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p6214168733 : Nat.Prime 6214168733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (229, 1), (144341, 1)]) (.cons p2 (.cons p47 (.cons p229 (.cons p144341 .nil)))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p20047 : Nat.Prime 20047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p3107084531 : Nat.Prime 3107084531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (1409, 1), (20047, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1409 (.cons p20047 .nil))))) (by decide +kernel)
private theorem p6214169063 : Nat.Prime 6214169063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3107084531, 1)]) (.cons p2 (.cons p3107084531 .nil)) (by decide +kernel)
private theorem row19706 : Covered 19706 19707 :=
  one (certified_pair (j:=19706) (d:=165) p6214168733 p6214169063 (by decide +kernel))
private theorem p4110317 : Nat.Prime 4110317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (67, 1), (313, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p313 .nil)))) (by decide +kernel)
private theorem p73985707 : Nat.Prime 73985707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (4110317, 1)]) (.cons p2 (.cons p3 (.cons p4110317 .nil))) (by decide +kernel)
private theorem p6214799389 : Nat.Prime 6214799389 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (73985707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73985707 .nil)))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p24859 : Nat.Prime 24859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p6214799719 : Nat.Prime 6214799719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (17, 1), (19, 1), (43, 1), (24859, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p43 (.cons p24859 .nil)))))) (by decide +kernel)
private theorem row19707 : Covered 19707 19708 :=
  one (certified_pair (j:=19707) (d:=165) p6214799389 p6214799719 (by decide +kernel))
private theorem p22031 : Nat.Prime 22031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2203, 1)]) (.cons p2 (.cons p5 (.cons p2203 .nil))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p141061 : Nat.Prime 141061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2351 .nil)))) (by decide +kernel)
private theorem p6215429783 : Nat.Prime 6215429783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (22031, 1), (141061, 1)]) (.cons p2 (.cons p22031 (.cons p141061 .nil))) (by decide +kernel)
private theorem p6215430701 : Nat.Prime 6215430701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (43, 1), (89, 1), (109, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p89 (.cons p109 (.cons p149 .nil)))))) (by decide +kernel)
private theorem row19708 : Covered 19708 19709 :=
  one (certified_pair (j:=19708) (d:=459) p6215429783 p6215430701 (by decide +kernel))
private theorem p125243 : Nat.Prime 125243 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (4817, 1)]) (.cons p2 (.cons p13 (.cons p4817 .nil))) (by decide +kernel)
private theorem p16532077 : Nat.Prime 16532077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (125243, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p125243 .nil)))) (by decide +kernel)
private theorem p6216060953 : Nat.Prime 6216060953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (16532077, 1)]) (.cons p2 (.cons p47 (.cons p16532077 .nil))) (by decide +kernel)
private theorem p20551 : Nat.Prime 20551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p6216060971 : Nat.Prime 6216060971 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (149, 1), (20551, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p149 (.cons p20551 .nil)))))) (by decide +kernel)
private theorem row19709 : Covered 19709 19710 :=
  one (certified_pair (j:=19709) (d:=9) p6216060953 p6216060971 (by decide +kernel))
private theorem p53353 : Nat.Prime 53353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6216691561 : Nat.Prime 6216691561 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (971, 1), (53353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p971 (.cons p53353 .nil))))) (by decide +kernel)
private theorem p6216691867 : Nat.Prime 6216691867 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (83, 1), (223, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p83 (.cons p223 (.cons p727 .nil))))))) (by decide +kernel)
private theorem row19710 : Covered 19710 19711 :=
  one (certified_pair (j:=19710) (d:=153) p6216691561 p6216691867 (by decide +kernel))
private theorem p19709 : Nat.Prime 19709 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (379, 1)]) (.cons p2 (.cons p13 (.cons p379 .nil))) (by decide +kernel)
private theorem p50139697 : Nat.Prime 50139697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (53, 1), (19709, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p19709 .nil)))) (by decide +kernel)
private theorem p6217322429 : Nat.Prime 6217322429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (50139697, 1)]) (.cons p2 (.cons p31 (.cons p50139697 .nil))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p2440079 : Nat.Prime 2440079 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (43, 1), (1669, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p4880159 : Nat.Prime 4880159 :=
  certified_prime (a:=7) (f:=[(2, 1), (2440079, 1)]) (.cons p2 (.cons p2440079 .nil)) (by decide +kernel)
private theorem p6217322567 : Nat.Prime 6217322567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (4880159, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4880159 .nil)))) (by decide +kernel)
private theorem row19711 : Covered 19711 19712 :=
  one (certified_pair (j:=19711) (d:=69) p6217322429 p6217322567 (by decide +kernel))
private theorem p2440327 : Nat.Prime 2440327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p599 .nil))))) (by decide +kernel)
private theorem p6217953197 : Nat.Prime 6217953197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (2440327, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2440327 .nil)))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p6217953431 : Nat.Prime 6217953431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (179, 1), (191, 1), (1399, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p179 (.cons p191 (.cons p1399 .nil)))))) (by decide +kernel)
private theorem row19712 : Covered 19712 19713 :=
  one (certified_pair (j:=19712) (d:=117) p6217953197 p6217953431 (by decide +kernel))
private theorem p30941 : Nat.Prime 30941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p6218584063 : Nat.Prime 6218584063 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (41, 1), (43, 1), (30941, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p43 (.cons p30941 .nil)))))) (by decide +kernel)
private theorem p6218584261 : Nat.Prime 6218584261 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (439, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p439 (.cons p1163 .nil))))))) (by decide +kernel)
private theorem row19713 : Covered 19713 19714 :=
  one (certified_pair (j:=19713) (d:=99) p6218584063 p6218584261 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p6219214733 : Nat.Prime 6219214733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (503, 1), (733, 1), (4217, 1)]) (.cons p2 (.cons p503 (.cons p733 (.cons p4217 .nil)))) (by decide +kernel)
private theorem p65777 : Nat.Prime 65777 :=
  certified_prime (a:=3) (f:=[(2, 4), (4111, 1)]) (.cons p2 (.cons p4111 .nil)) (by decide +kernel)
private theorem p6219215351 : Nat.Prime 6219215351 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (31, 1), (61, 1), (65777, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p61 (.cons p65777 .nil))))) (by decide +kernel)
private theorem row19714 : Covered 19714 19715 :=
  one (certified_pair (j:=19714) (d:=309) p6219214733 p6219215351 (by decide +kernel))
private theorem p178567 : Nat.Prime 178567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29761, 1)]) (.cons p2 (.cons p3 (.cons p29761 .nil))) (by decide +kernel)
private theorem p3109922873 : Nat.Prime 3109922873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (311, 1), (178567, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p178567 .nil)))) (by decide +kernel)
private theorem p6219845747 : Nat.Prime 6219845747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3109922873, 1)]) (.cons p2 (.cons p3109922873 .nil)) (by decide +kernel)
private theorem p7068007 : Nat.Prime 7068007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (73, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p163 .nil))))) (by decide +kernel)
private theorem p6219846161 : Nat.Prime 6219846161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (7068007, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7068007 .nil)))) (by decide +kernel)
private theorem row19715 : Covered 19715 19716 :=
  one (certified_pair (j:=19715) (d:=207) p6219845747 p6219846161 (by decide +kernel))
private theorem p14010083 : Nat.Prime 14010083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1), (2017, 1)]) (.cons p2 (.cons p23 (.cons p151 (.cons p2017 .nil)))) (by decide +kernel)
private theorem p6220476853 : Nat.Prime 6220476853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (14010083, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p14010083 .nil)))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p397373 : Nat.Prime 397373 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (2423, 1)]) (.cons p2 (.cons p41 (.cons p2423 .nil))) (by decide +kernel)
private theorem p6220476943 : Nat.Prime 6220476943 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (2609, 1), (397373, 1)]) (.cons p2 (.cons p3 (.cons p2609 (.cons p397373 .nil)))) (by decide +kernel)
private theorem row19716 : Covered 19716 19717 :=
  one (certified_pair (j:=19716) (d:=45) p6220476853 p6220476943 (by decide +kernel))
private theorem p1555276717 : Nat.Prime 1555276717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (647, 1), (9539, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p647 (.cons p9539 .nil))))) (by decide +kernel)
private theorem p6221106869 : Nat.Prime 6221106869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1555276717, 1)]) (.cons p2 (.cons p1555276717 .nil)) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p25469 : Nat.Prime 25469 :=
  certified_prime (a:=2) (f:=[(2, 2), (6367, 1)]) (.cons p2 (.cons p6367 .nil)) (by decide +kernel)
private theorem p122131 : Nat.Prime 122131 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p59 .nil))))) (by decide +kernel)
private theorem p6221108879 : Nat.Prime 6221108879 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (25469, 1), (122131, 1)]) (.cons p2 (.cons p25469 (.cons p122131 .nil))) (by decide +kernel)
private theorem row19717 : Covered 19717 19718 :=
  one (certified_pair (j:=19717) (d:=1005) p6221106869 p6221108879 (by decide +kernel))
private theorem p815431 : Nat.Prime 815431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p6221738531 : Nat.Prime 6221738531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (109, 1), (815431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p109 (.cons p815431 .nil))))) (by decide +kernel)
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p16193 : Nat.Prime 16193 :=
  certified_prime (a:=5) (f:=[(2, 6), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p6221739233 : Nat.Prime 6221739233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (12007, 1), (16193, 1)]) (.cons p2 (.cons p12007 (.cons p16193 .nil))) (by decide +kernel)
private theorem row19718 : Covered 19718 19719 :=
  one (certified_pair (j:=19718) (d:=351) p6221738531 p6221739233 (by decide +kernel))
private theorem p20759 : Nat.Prime 20759 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p97 (.cons p107 .nil))) (by decide +kernel)
private theorem p41519 : Nat.Prime 41519 :=
  certified_prime (a:=7) (f:=[(2, 1), (20759, 1)]) (.cons p2 (.cons p20759 .nil)) (by decide +kernel)
private theorem p6222369493 : Nat.Prime 6222369493 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (23, 1), (181, 1), (41519, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p181 (.cons p41519 .nil))))) (by decide +kernel)
private theorem p11597 : Nat.Prime 11597 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p223 .nil))) (by decide +kernel)
private theorem p6222370351 : Nat.Prime 6222370351 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2), (73, 1), (11597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 (.cons p11597 .nil)))))) (by decide +kernel)
private theorem row19719 : Covered 19719 19720 :=
  one (certified_pair (j:=19719) (d:=429) p6222369493 p6222370351 (by decide +kernel))
private theorem p5626583 : Nat.Prime 5626583 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (97, 2)]) (.cons p2 (.cons p13 (.cons p23 (.cons p97 .nil)))) (by decide +kernel)
private theorem p6223000799 : Nat.Prime 6223000799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (79, 1), (5626583, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p5626583 .nil)))) (by decide +kernel)
private theorem p1555750297 : Nat.Prime 1555750297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (71, 1), (271, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p271 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p6223001189 : Nat.Prime 6223001189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1555750297, 1)]) (.cons p2 (.cons p1555750297 .nil)) (by decide +kernel)
private theorem row19720 : Covered 19720 19721 :=
  one (certified_pair (j:=19720) (d:=195) p6223000799 p6223001189 (by decide +kernel))
private theorem p38923 : Nat.Prime 38923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p141446183 : Nat.Prime 141446183 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (79, 1), (38923, 1)]) (.cons p2 (.cons p23 (.cons p79 (.cons p38923 .nil)))) (by decide +kernel)
private theorem p6223632053 : Nat.Prime 6223632053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (141446183, 1)]) (.cons p2 (.cons p11 (.cons p141446183 .nil))) (by decide +kernel)
private theorem p23747 : Nat.Prime 23747 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (383, 1)]) (.cons p2 (.cons p31 (.cons p383 .nil))) (by decide +kernel)
private theorem p427447 : Nat.Prime 427447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23747, 1)]) (.cons p2 (.cons p3 (.cons p23747 .nil))) (by decide +kernel)
private theorem p1709789 : Nat.Prime 1709789 :=
  certified_prime (a:=2) (f:=[(2, 2), (427447, 1)]) (.cons p2 (.cons p427447 .nil)) (by decide +kernel)
private theorem p34195781 : Nat.Prime 34195781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1709789, 1)]) (.cons p2 (.cons p5 (.cons p1709789 .nil))) (by decide +kernel)
private theorem p6223632143 : Nat.Prime 6223632143 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (34195781, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p34195781 .nil)))) (by decide +kernel)
private theorem row19721 : Covered 19721 19722 :=
  one (certified_pair (j:=19721) (d:=45) p6223632053 p6223632143 (by decide +kernel))
private theorem p12421 : Nat.Prime 12421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20879 : Nat.Prime 20879 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p41759 : Nat.Prime 41759 :=
  certified_prime (a:=7) (f:=[(2, 1), (20879, 1)]) (.cons p2 (.cons p20879 .nil)) (by decide +kernel)
private theorem p6224262469 : Nat.Prime 6224262469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (12421, 1), (41759, 1)]) (.cons p2 (.cons p3 (.cons p12421 (.cons p41759 .nil)))) (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p54598807 : Nat.Prime 54598807 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (163, 1), (6203, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p6203 .nil)))) (by decide +kernel)
private theorem p6224263999 : Nat.Prime 6224263999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (54598807, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p54598807 .nil)))) (by decide +kernel)
private theorem row19722 : Covered 19722 19723 :=
  one (certified_pair (j:=19722) (d:=765) p6224262469 p6224263999 (by decide +kernel))
private theorem p308041 : Nat.Prime 308041 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p151 .nil))))) (by decide +kernel)
private theorem p3696493 : Nat.Prime 3696493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (308041, 1)]) (.cons p2 (.cons p3 (.cons p308041 .nil))) (by decide +kernel)
private theorem p6224894213 : Nat.Prime 6224894213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (421, 1), (3696493, 1)]) (.cons p2 (.cons p421 (.cons p3696493 .nil))) (by decide +kernel)
private theorem p441169 : Nat.Prime 441169 :=
  certified_prime (a:=38) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6224894591 : Nat.Prime 6224894591 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (83, 1), (441169, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p83 (.cons p441169 .nil))))) (by decide +kernel)
private theorem row19723 : Covered 19723 19724 :=
  one (certified_pair (j:=19723) (d:=189) p6224894213 p6224894591 (by decide +kernel))
private theorem p10513 : Nat.Prime 10513 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p6225525263 : Nat.Prime 6225525263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (2447, 1), (10513, 1)]) (.cons p2 (.cons p11 (.cons p2447 (.cons p10513 .nil)))) (by decide +kernel)
private theorem p10597 : Nat.Prime 10597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p16382963 : Nat.Prime 16382963 :=
  certified_prime (a:=2) (f:=[(2, 1), (773, 1), (10597, 1)]) (.cons p2 (.cons p773 (.cons p10597 .nil))) (by decide +kernel)
private theorem p6225525941 : Nat.Prime 6225525941 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (16382963, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p16382963 .nil)))) (by decide +kernel)
private theorem row19724 : Covered 19724 19725 :=
  one (certified_pair (j:=19724) (d:=339) p6225525263 p6225525941 (by decide +kernel))
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2470697 : Nat.Prime 2470697 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (6571, 1)]) (.cons p2 (.cons p47 (.cons p6571 .nil))) (by decide +kernel)
private theorem p6226156441 : Nat.Prime 6226156441 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (2470697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2470697 .nil))))) (by decide +kernel)
private theorem p244393 : Nat.Prime 244393 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p599 .nil)))) (by decide +kernel)
private theorem p5376647 : Nat.Prime 5376647 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (244393, 1)]) (.cons p2 (.cons p11 (.cons p244393 .nil))) (by decide +kernel)
private theorem p6226157227 : Nat.Prime 6226157227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (193, 1), (5376647, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p5376647 .nil)))) (by decide +kernel)
private theorem row19725 : Covered 19725 19726 :=
  one (certified_pair (j:=19725) (d:=393) p6226156441 p6226157227 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p40841 : Nat.Prime 40841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p1061867 : Nat.Prime 1061867 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (40841, 1)]) (.cons p2 (.cons p13 (.cons p40841 .nil))) (by decide +kernel)
private theorem p6226788089 : Nat.Prime 6226788089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (733, 1), (1061867, 1)]) (.cons p2 (.cons p733 (.cons p1061867 .nil))) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p23399 : Nat.Prime 23399 :=
  certified_prime (a:=17) (f:=[(2, 1), (11699, 1)]) (.cons p2 (.cons p11699 .nil)) (by decide +kernel)
private theorem p187193 : Nat.Prime 187193 :=
  certified_prime (a:=3) (f:=[(2, 3), (23399, 1)]) (.cons p2 (.cons p23399 .nil)) (by decide +kernel)
private theorem p40433689 : Nat.Prime 40433689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (187193, 1)]) (.cons p2 (.cons p3 (.cons p187193 .nil))) (by decide +kernel)
private theorem p6226788107 : Nat.Prime 6226788107 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (40433689, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p40433689 .nil)))) (by decide +kernel)
private theorem row19726 : Covered 19726 19727 :=
  one (certified_pair (j:=19726) (d:=9) p6226788089 p6226788107 (by decide +kernel))
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6227419391 : Nat.Prime 6227419391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (191, 1), (653, 1), (4993, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p653 (.cons p4993 .nil))))) (by decide +kernel)
private theorem p6227419397 : Nat.Prime 6227419397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (17, 2), (211, 2)]) (.cons p2 (.cons p11 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem row19727 : Covered 19727 19728 :=
  one (certified_pair (j:=19727) (d:=3) p6227419391 p6227419397 (by decide +kernel))
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p6228050431 : Nat.Prime 6228050431 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (503, 1), (8423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p503 (.cons p8423 .nil)))))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p163363 : Nat.Prime 163363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p6228051013 : Nat.Prime 6228051013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (353, 1), (163363, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p163363 .nil)))) (by decide +kernel)
private theorem row19728 : Covered 19728 19729 :=
  one (certified_pair (j:=19728) (d:=291) p6228050431 p6228051013 (by decide +kernel))
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p222452929 : Nat.Prime 222452929 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (137, 1), (2819, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2819 .nil)))) (by decide +kernel)
private theorem p6228682013 : Nat.Prime 6228682013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (222452929, 1)]) (.cons p2 (.cons p7 (.cons p222452929 .nil))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p62286821 : Nat.Prime 62286821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (883, 1), (3527, 1)]) (.cons p2 (.cons p5 (.cons p883 (.cons p3527 .nil)))) (by decide +kernel)
private theorem p124573643 : Nat.Prime 124573643 :=
  certified_prime (a:=2) (f:=[(2, 1), (62286821, 1)]) (.cons p2 (.cons p62286821 .nil)) (by decide +kernel)
private theorem p6228682151 : Nat.Prime 6228682151 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 2), (124573643, 1)]) (.cons p2 (.cons p5 (.cons p124573643 .nil))) (by decide +kernel)
private theorem row19729 : Covered 19729 19730 :=
  one (certified_pair (j:=19729) (d:=69) p6228682013 p6228682151 (by decide +kernel))
private theorem p581201 : Nat.Prime 581201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (1453, 1)]) (.cons p2 (.cons p5 (.cons p1453 .nil))) (by decide +kernel)
private theorem p6229312319 : Nat.Prime 6229312319 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (23, 1), (233, 1), (581201, 1)]) (.cons p2 (.cons p23 (.cons p233 (.cons p581201 .nil)))) (by decide +kernel)
private theorem p613363 : Nat.Prime 613363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p677 .nil)))) (by decide +kernel)
private theorem p6229314629 : Nat.Prime 6229314629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2539, 1), (613363, 1)]) (.cons p2 (.cons p2539 (.cons p613363 .nil))) (by decide +kernel)
private theorem row19730 : Covered 19730 19731 :=
  one (certified_pair (j:=19730) (d:=1155) p6229312319 p6229314629 (by decide +kernel))
private theorem p32447629 : Nat.Prime 32447629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (17, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p43 (.cons p137 .nil))))) (by decide +kernel)
private theorem p6229944769 : Nat.Prime 6229944769 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 1), (32447629, 1)]) (.cons p2 (.cons p3 (.cons p32447629 .nil))) (by decide +kernel)
private theorem p66457 : Nat.Prime 66457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p346108057 : Nat.Prime 346108057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (31, 1), (66457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p66457 .nil))))) (by decide +kernel)
private theorem p6229945027 : Nat.Prime 6229945027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (346108057, 1)]) (.cons p2 (.cons p3 (.cons p346108057 .nil))) (by decide +kernel)
private theorem row19731 : Covered 19731 19732 :=
  one (certified_pair (j:=19731) (d:=129) p6229944769 p6229945027 (by decide +kernel))
private theorem p404951 : Nat.Prime 404951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p89 .nil))))) (by decide +kernel)
private theorem p6230576087 : Nat.Prime 6230576087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (157, 1), (404951, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p404951 .nil)))) (by decide +kernel)
private theorem p17351 : Nat.Prime 17351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p34703 : Nat.Prime 34703 :=
  certified_prime (a:=5) (f:=[(2, 1), (17351, 1)]) (.cons p2 (.cons p17351 .nil)) (by decide +kernel)
private theorem p6230576621 : Nat.Prime 6230576621 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (47, 1), (191, 1), (34703, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p191 (.cons p34703 .nil))))) (by decide +kernel)
private theorem row19732 : Covered 19732 19733 :=
  one (certified_pair (j:=19732) (d:=267) p6230576087 p6230576621 (by decide +kernel))
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p331553 : Nat.Prime 331553 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (797, 1)]) (.cons p2 (.cons p13 (.cons p797 .nil))) (by decide +kernel)
private theorem p6231207083 : Nat.Prime 6231207083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (9397, 1), (331553, 1)]) (.cons p2 (.cons p9397 (.cons p331553 .nil))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p187687 : Nat.Prime 187687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (10427, 1)]) (.cons p2 (.cons p3 (.cons p10427 .nil))) (by decide +kernel)
private theorem p31156043 : Nat.Prime 31156043 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (187687, 1)]) (.cons p2 (.cons p83 (.cons p187687 .nil))) (by decide +kernel)
private theorem p6231208601 : Nat.Prime 6231208601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (31156043, 1)]) (.cons p2 (.cons p5 (.cons p31156043 .nil))) (by decide +kernel)
private theorem row19733 : Covered 19733 19734 :=
  one (certified_pair (j:=19733) (d:=759) p6231207083 p6231208601 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p16943 : Nat.Prime 16943 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (197, 1)]) (.cons p2 (.cons p43 (.cons p197 .nil))) (by decide +kernel)
private theorem p20365487 : Nat.Prime 20365487 :=
  certified_prime (a:=5) (f:=[(2, 1), (601, 1), (16943, 1)]) (.cons p2 (.cons p601 (.cons p16943 .nil))) (by decide +kernel)
private theorem p6231839023 : Nat.Prime 6231839023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (20365487, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p20365487 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6231839701 : Nat.Prime 6231839701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (37, 1), (509, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p509 (.cons p1103 .nil)))))) (by decide +kernel)
private theorem row19734 : Covered 19734 19735 :=
  one (certified_pair (j:=19734) (d:=339) p6231839023 p6231839701 (by decide +kernel))
private theorem p29851 : Nat.Prime 29851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p13049 : Nat.Prime 13049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p233 .nil))) (by decide +kernel)
private theorem p104393 : Nat.Prime 104393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13049, 1)]) (.cons p2 (.cons p13049 .nil)) (by decide +kernel)
private theorem p6232470887 : Nat.Prime 6232470887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29851, 1), (104393, 1)]) (.cons p2 (.cons p29851 (.cons p104393 .nil))) (by decide +kernel)
private theorem p323933 : Nat.Prime 323933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p503 .nil)))) (by decide +kernel)
private theorem p311623547 : Nat.Prime 311623547 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (37, 1), (323933, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p323933 .nil)))) (by decide +kernel)
private theorem p6232470941 : Nat.Prime 6232470941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (311623547, 1)]) (.cons p2 (.cons p5 (.cons p311623547 .nil))) (by decide +kernel)
private theorem row19735 : Covered 19735 19736 :=
  one (certified_pair (j:=19735) (d:=27) p6232470887 p6232470941 (by decide +kernel))
private theorem p13963 : Nat.Prime 13963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p335113 : Nat.Prime 335113 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (13963, 1)]) (.cons p2 (.cons p3 (.cons p13963 .nil))) (by decide +kernel)
private theorem p10053391 : Nat.Prime 10053391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (335113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p335113 .nil)))) (by decide +kernel)
private theorem p3116551211 : Nat.Prime 3116551211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (10053391, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p10053391 .nil)))) (by decide +kernel)
private theorem p6233102423 : Nat.Prime 6233102423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3116551211, 1)]) (.cons p2 (.cons p3116551211 .nil)) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p14737 : Nat.Prime 14737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p6233102573 : Nat.Prime 6233102573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (2579, 1), (14737, 1)]) (.cons p2 (.cons p41 (.cons p2579 (.cons p14737 .nil)))) (by decide +kernel)
private theorem row19736 : Covered 19736 19737 :=
  one (certified_pair (j:=19736) (d:=75) p6233102423 p6233102573 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11239 : Nat.Prime 11239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p6233733829 : Nat.Prime 6233733829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (31, 1), (71, 1), (11239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p71 (.cons p11239 .nil)))))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p1038955733 : Nat.Prime 1038955733 :=
  certified_prime (a:=2) (f:=[(2, 2), (293, 1), (379, 1), (2339, 1)]) (.cons p2 (.cons p293 (.cons p379 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p6233734399 : Nat.Prime 6233734399 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1038955733, 1)]) (.cons p2 (.cons p3 (.cons p1038955733 .nil))) (by decide +kernel)
private theorem row19737 : Covered 19737 19738 :=
  one (certified_pair (j:=19737) (d:=285) p6233733829 p6233734399 (by decide +kernel))
private theorem p7792957 : Nat.Prime 7792957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p124687313 : Nat.Prime 124687313 :=
  certified_prime (a:=3) (f:=[(2, 4), (7792957, 1)]) (.cons p2 (.cons p7792957 .nil)) (by decide +kernel)
private theorem p6234365651 : Nat.Prime 6234365651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (124687313, 1)]) (.cons p2 (.cons p5 (.cons p124687313 .nil))) (by decide +kernel)
private theorem p6234365873 : Nat.Prime 6234365873 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (7, 1), (103, 1), (277, 1), (1951, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p277 (.cons p1951 .nil))))) (by decide +kernel)
private theorem row19738 : Covered 19738 19739 :=
  one (certified_pair (j:=19738) (d:=111) p6234365651 p6234365873 (by decide +kernel))
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p382703 : Nat.Prime 382703 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (1069, 1)]) (.cons p2 (.cons p179 (.cons p1069 .nil))) (by decide +kernel)
private theorem p6234997277 : Nat.Prime 6234997277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4073, 1), (382703, 1)]) (.cons p2 (.cons p4073 (.cons p382703 .nil))) (by decide +kernel)
private theorem p143419 : Nat.Prime 143419 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p6234997607 : Nat.Prime 6234997607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (21737, 1), (143419, 1)]) (.cons p2 (.cons p21737 (.cons p143419 .nil))) (by decide +kernel)
private theorem row19739 : Covered 19739 19740 :=
  one (certified_pair (j:=19739) (d:=165) p6234997277 p6234997607 (by decide +kernel))
private theorem p35951 : Nat.Prime 35951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (719, 1)]) (.cons p2 (.cons p5 (.cons p719 .nil))) (by decide +kernel)
private theorem p346423837 : Nat.Prime 346423837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (73, 1), (35951, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p35951 .nil))))) (by decide +kernel)
private theorem p6235629067 : Nat.Prime 6235629067 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (346423837, 1)]) (.cons p2 (.cons p3 (.cons p346423837 .nil))) (by decide +kernel)
private theorem p82613 : Nat.Prime 82613 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1087, 1)]) (.cons p2 (.cons p19 (.cons p1087 .nil))) (by decide +kernel)
private theorem p6235629241 : Nat.Prime 6235629241 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (37, 1), (82613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 (.cons p82613 .nil)))))) (by decide +kernel)
private theorem row19740 : Covered 19740 19741 :=
  one (certified_pair (j:=19740) (d:=87) p6235629067 p6235629241 (by decide +kernel))
private theorem p38153 : Nat.Prime 38153 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p81727 : Nat.Prime 81727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p257 .nil)))) (by decide +kernel)
private theorem p6236260463 : Nat.Prime 6236260463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (38153, 1), (81727, 1)]) (.cons p2 (.cons p38153 (.cons p81727 .nil))) (by decide +kernel)
private theorem p87721 : Nat.Prime 87721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p6236261333 : Nat.Prime 6236261333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (2539, 1), (87721, 1)]) (.cons p2 (.cons p7 (.cons p2539 (.cons p87721 .nil)))) (by decide +kernel)
private theorem row19741 : Covered 19741 19742 :=
  one (certified_pair (j:=19741) (d:=435) p6236260463 p6236261333 (by decide +kernel))
private theorem p6287 : Nat.Prime 6287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p449 .nil))) (by decide +kernel)
private theorem p6236892611 : Nat.Prime 6236892611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 2), (587, 1), (6287, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p587 (.cons p6287 .nil))))) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12589 : Nat.Prime 12589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p1049 .nil))) (by decide +kernel)
private theorem p6236892737 : Nat.Prime 6236892737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7741, 1), (12589, 1)]) (.cons p2 (.cons p7741 (.cons p12589 .nil))) (by decide +kernel)
private theorem row19742 : Covered 19742 19743 :=
  one (certified_pair (j:=19742) (d:=63) p6236892611 p6236892737 (by decide +kernel))
private theorem p26489 : Nat.Prime 26489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11178359 : Nat.Prime 11178359 :=
  certified_prime (a:=11) (f:=[(2, 1), (211, 1), (26489, 1)]) (.cons p2 (.cons p211 (.cons p26489 .nil))) (by decide +kernel)
private theorem p6237524323 : Nat.Prime 6237524323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (11178359, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p11178359 .nil)))) (by decide +kernel)
private theorem p44351 : Nat.Prime 44351 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (887, 1)]) (.cons p2 (.cons p5 (.cons p887 .nil))) (by decide +kernel)
private theorem p6237524641 : Nat.Prime 6237524641 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (293, 1), (44351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p44351 .nil))))) (by decide +kernel)
private theorem row19743 : Covered 19743 19744 :=
  one (certified_pair (j:=19743) (d:=159) p6237524323 p6237524641 (by decide +kernel))
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4873559 : Nat.Prime 4873559 :=
  certified_prime (a:=11) (f:=[(2, 1), (317, 1), (7687, 1)]) (.cons p2 (.cons p317 (.cons p7687 .nil))) (by decide +kernel)
private theorem p9747119 : Nat.Prime 9747119 :=
  certified_prime (a:=7) (f:=[(2, 1), (4873559, 1)]) (.cons p2 (.cons p4873559 .nil)) (by decide +kernel)
private theorem p77976953 : Nat.Prime 77976953 :=
  certified_prime (a:=3) (f:=[(2, 3), (9747119, 1)]) (.cons p2 (.cons p9747119 .nil)) (by decide +kernel)
private theorem p6238156241 : Nat.Prime 6238156241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (77976953, 1)]) (.cons p2 (.cons p5 (.cons p77976953 .nil))) (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p278489 : Nat.Prime 278489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (4973, 1)]) (.cons p2 (.cons p7 (.cons p4973 .nil))) (by decide +kernel)
private theorem p2227913 : Nat.Prime 2227913 :=
  certified_prime (a:=3) (f:=[(2, 3), (278489, 1)]) (.cons p2 (.cons p278489 .nil)) (by decide +kernel)
private theorem p3119078201 : Nat.Prime 3119078201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (2227913, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2227913 .nil)))) (by decide +kernel)
private theorem p6238156403 : Nat.Prime 6238156403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3119078201, 1)]) (.cons p2 (.cons p3119078201 .nil)) (by decide +kernel)
private theorem row19744 : Covered 19744 19745 :=
  one (certified_pair (j:=19744) (d:=81) p6238156241 p6238156403 (by decide +kernel))
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p69929 : Nat.Prime 69929 :=
  certified_prime (a:=3) (f:=[(2, 3), (8741, 1)]) (.cons p2 (.cons p8741 .nil)) (by decide +kernel)
private theorem p4755173 : Nat.Prime 4755173 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (69929, 1)]) (.cons p2 (.cons p17 (.cons p69929 .nil))) (by decide +kernel)
private theorem p3119393489 : Nat.Prime 3119393489 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (4755173, 1)]) (.cons p2 (.cons p41 (.cons p4755173 .nil))) (by decide +kernel)
private theorem p6238786979 : Nat.Prime 6238786979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3119393489, 1)]) (.cons p2 (.cons p3119393489 .nil)) (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p194962169 : Nat.Prime 194962169 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (311, 1), (3407, 1)]) (.cons p2 (.cons p23 (.cons p311 (.cons p3407 .nil)))) (by decide +kernel)
private theorem p6238789409 : Nat.Prime 6238789409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (194962169, 1)]) (.cons p2 (.cons p194962169 .nil)) (by decide +kernel)
private theorem row19745 : Covered 19745 19746 :=
  one (certified_pair (j:=19745) (d:=1215) p6238786979 p6238789409 (by decide +kernel))
private theorem p3170437 : Nat.Prime 3170437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (431, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p431 (.cons p613 .nil)))) (by decide +kernel)
private theorem p6239420017 : Nat.Prime 6239420017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (41, 1), (3170437, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3170437 .nil)))) (by decide +kernel)
private theorem p10267 : Nat.Prime 10267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1039903363 : Nat.Prime 1039903363 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (17, 1), (331, 1), (10267, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p331 (.cons p10267 .nil))))) (by decide +kernel)
private theorem p6239420179 : Nat.Prime 6239420179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1039903363, 1)]) (.cons p2 (.cons p3 (.cons p1039903363 .nil))) (by decide +kernel)
private theorem row19746 : Covered 19746 19747 :=
  one (certified_pair (j:=19746) (d:=81) p6239420017 p6239420179 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p6240051929 : Nat.Prime 6240051929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (59, 1), (443, 1), (2713, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p443 (.cons p2713 .nil))))) (by decide +kernel)
private theorem p24181 : Nat.Prime 24181 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p32257 : Nat.Prime 32257 :=
  certified_prime (a:=15) (f:=[(2, 9), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3120026069 : Nat.Prime 3120026069 :=
  certified_prime (a:=2) (f:=[(2, 2), (24181, 1), (32257, 1)]) (.cons p2 (.cons p24181 (.cons p32257 .nil))) (by decide +kernel)
private theorem p6240052139 : Nat.Prime 6240052139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3120026069, 1)]) (.cons p2 (.cons p3120026069 .nil)) (by decide +kernel)
private theorem row19747 : Covered 19747 19748 :=
  one (certified_pair (j:=19747) (d:=105) p6240051929 p6240052139 (by decide +kernel))
private theorem p767423 : Nat.Prime 767423 :=
  certified_prime (a:=5) (f:=[(2, 1), (353, 1), (1087, 1)]) (.cons p2 (.cons p353 (.cons p1087 .nil))) (by decide +kernel)
private theorem p6240683837 : Nat.Prime 6240683837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (107, 1), (767423, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p767423 .nil)))) (by decide +kernel)
private theorem p49123 : Nat.Prime 49123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2729, 1)]) (.cons p2 (.cons p3 (.cons p2729 .nil))) (by decide +kernel)
private theorem p63521 : Nat.Prime 63521 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p397 .nil))) (by decide +kernel)
private theorem p6240684167 : Nat.Prime 6240684167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (49123, 1), (63521, 1)]) (.cons p2 (.cons p49123 (.cons p63521 .nil))) (by decide +kernel)
private theorem row19748 : Covered 19748 19749 :=
  one (certified_pair (j:=19748) (d:=165) p6240683837 p6240684167 (by decide +kernel))
private theorem p6241315513 : Nat.Prime 6241315513 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (23, 2), (593, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p593 (.cons p829 .nil))))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6241316491 : Nat.Prime 6241316491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (29, 1), (31, 1), (2857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p31 (.cons p2857 .nil)))))) (by decide +kernel)
private theorem row19749 : Covered 19749 19750 :=
  one (certified_pair (j:=19749) (d:=489) p6241315513 p6241316491 (by decide +kernel))
private theorem p148873 : Nat.Prime 148873 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (6203, 1)]) (.cons p2 (.cons p3 (.cons p6203 .nil))) (by decide +kernel)
private theorem p1560486787 : Nat.Prime 1560486787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1747, 1), (148873, 1)]) (.cons p2 (.cons p3 (.cons p1747 (.cons p148873 .nil)))) (by decide +kernel)
private theorem p6241947149 : Nat.Prime 6241947149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1560486787, 1)]) (.cons p2 (.cons p1560486787 .nil)) (by decide +kernel)
private theorem p27619243 : Nat.Prime 27619243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (37, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p2539 .nil))))) (by decide +kernel)
private theorem p6241948919 : Nat.Prime 6241948919 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (113, 1), (27619243, 1)]) (.cons p2 (.cons p113 (.cons p27619243 .nil))) (by decide +kernel)
private theorem row19750 : Covered 19750 19751 :=
  one (certified_pair (j:=19750) (d:=885) p6241947149 p6241948919 (by decide +kernel))
private theorem p86729 : Nat.Prime 86729 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p293 .nil))) (by decide +kernel)
private theorem p6242579963 : Nat.Prime 6242579963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (73, 1), (86729, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p73 (.cons p86729 .nil))))) (by decide +kernel)
private theorem p2371801 : Nat.Prime 2371801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (59, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p67 .nil))))) (by decide +kernel)
private theorem p6242580233 : Nat.Prime 6242580233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (47, 1), (2371801, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p2371801 .nil)))) (by decide +kernel)
private theorem row19751 : Covered 19751 19752 :=
  one (certified_pair (j:=19751) (d:=135) p6242579963 p6242580233 (by decide +kernel))
private theorem p29101 : Nat.Prime 29101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p6243212137 : Nat.Prime 6243212137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (1277, 1), (29101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1277 (.cons p29101 .nil))))) (by decide +kernel)
private theorem p6243212251 : Nat.Prime 6243212251 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (11, 1), (193, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p193 (.cons p1307 .nil)))))) (by decide +kernel)
private theorem row19752 : Covered 19752 19753 :=
  one (certified_pair (j:=19752) (d:=57) p6243212137 p6243212251 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1311181 : Nat.Prime 1311181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p6243843923 : Nat.Prime 6243843923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2381, 1), (1311181, 1)]) (.cons p2 (.cons p2381 (.cons p1311181 .nil))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p6243844721 : Nat.Prime 6243844721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (37, 2), (47, 1), (1213, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p47 (.cons p1213 .nil))))) (by decide +kernel)
private theorem row19753 : Covered 19753 19754 :=
  one (certified_pair (j:=19753) (d:=399) p6243843923 p6243844721 (by decide +kernel))
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p51787 : Nat.Prime 51787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p6244476461 : Nat.Prime 6244476461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (6029, 1), (51787, 1)]) (.cons p2 (.cons p5 (.cons p6029 (.cons p51787 .nil)))) (by decide +kernel)
private theorem p6244476503 : Nat.Prime 6244476503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (73, 1), (113, 1), (1811, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p73 (.cons p113 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem row19754 : Covered 19754 19755 :=
  one (certified_pair (j:=19754) (d:=21) p6244476461 p6244476503 (by decide +kernel))
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p77513 : Nat.Prime 77513 :=
  certified_prime (a:=3) (f:=[(2, 3), (9689, 1)]) (.cons p2 (.cons p9689 .nil)) (by decide +kernel)
private theorem p155027 : Nat.Prime 155027 :=
  certified_prime (a:=2) (f:=[(2, 1), (77513, 1)]) (.cons p2 (.cons p77513 .nil)) (by decide +kernel)
private theorem p6245107669 : Nat.Prime 6245107669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (373, 1), (155027, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p155027 .nil)))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p228307 : Nat.Prime 228307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (2927, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2927 .nil)))) (by decide +kernel)
private theorem p6245109679 : Nat.Prime 6245109679 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (47, 1), (97, 1), (228307, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p97 (.cons p228307 .nil))))) (by decide +kernel)
private theorem row19755 : Covered 19755 19756 :=
  one (certified_pair (j:=19755) (d:=1005) p6245107669 p6245109679 (by decide +kernel))
private theorem p39509 : Nat.Prime 39509 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p39521 : Nat.Prime 39521 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6245740757 : Nat.Prime 6245740757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (39509, 1), (39521, 1)]) (.cons p2 (.cons p39509 (.cons p39521 .nil))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p28547 : Nat.Prime 28547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2039, 1)]) (.cons p2 (.cons p7 (.cons p2039 .nil))) (by decide +kernel)
private theorem p3122870519 : Nat.Prime 3122870519 :=
  certified_prime (a:=13) (f:=[(2, 1), (83, 1), (659, 1), (28547, 1)]) (.cons p2 (.cons p83 (.cons p659 (.cons p28547 .nil)))) (by decide +kernel)
private theorem p6245741039 : Nat.Prime 6245741039 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3122870519, 1)]) (.cons p2 (.cons p3122870519 .nil)) (by decide +kernel)
private theorem row19756 : Covered 19756 19757 :=
  one (certified_pair (j:=19756) (d:=141) p6245740757 p6245741039 (by decide +kernel))
private theorem p15511 : Nat.Prime 15511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p6246372767 : Nat.Prime 6246372767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (271, 1), (743, 1), (15511, 1)]) (.cons p2 (.cons p271 (.cons p743 (.cons p15511 .nil)))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p6246373541 : Nat.Prime 6246373541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (2143, 1), (13249, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2143 (.cons p13249 .nil))))) (by decide +kernel)
private theorem row19757 : Covered 19757 19758 :=
  one (certified_pair (j:=19757) (d:=387) p6246372767 p6246373541 (by decide +kernel))
private theorem p16526467 : Nat.Prime 16526467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (23, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p23 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p6247004527 : Nat.Prime 6247004527 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (16526467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16526467 .nil)))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p6247006357 : Nat.Prime 6247006357 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (4273, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4273 (.cons p5297 .nil))))) (by decide +kernel)
private theorem row19758 : Covered 19758 19759 :=
  one (certified_pair (j:=19758) (d:=915) p6247004527 p6247006357 (by decide +kernel))
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p99991 : Nat.Prime 99991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6247637663 : Nat.Prime 6247637663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (4463, 1), (99991, 1)]) (.cons p2 (.cons p7 (.cons p4463 (.cons p99991 .nil)))) (by decide +kernel)
private theorem p6247637861 : Nat.Prime 6247637861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (443, 1), (457, 1), (1543, 1)]) (.cons p2 (.cons p5 (.cons p443 (.cons p457 (.cons p1543 .nil))))) (by decide +kernel)
private theorem row19759 : Covered 19759 19760 :=
  one (certified_pair (j:=19759) (d:=99) p6247637663 p6247637861 (by decide +kernel))
private theorem p1992433 : Nat.Prime 1992433 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (13, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p103 .nil))))) (by decide +kernel)
private theorem p6248269889 : Nat.Prime 6248269889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 2), (1992433, 1)]) (.cons p2 (.cons p7 (.cons p1992433 .nil))) (by decide +kernel)
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p89123 : Nat.Prime 89123 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4051, 1)]) (.cons p2 (.cons p11 (.cons p4051 .nil))) (by decide +kernel)
private theorem p178247 : Nat.Prime 178247 :=
  certified_prime (a:=5) (f:=[(2, 1), (89123, 1)]) (.cons p2 (.cons p89123 .nil)) (by decide +kernel)
private theorem p6248270339 : Nat.Prime 6248270339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (1031, 1), (178247, 1)]) (.cons p2 (.cons p17 (.cons p1031 (.cons p178247 .nil)))) (by decide +kernel)
private theorem row19760 : Covered 19760 19761 :=
  one (certified_pair (j:=19760) (d:=225) p6248269889 p6248270339 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p53281 : Nat.Prime 53281 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6248902243 : Nat.Prime 6248902243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (1777, 1), (53281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1777 (.cons p53281 .nil))))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p943373 : Nat.Prime 943373 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (1303, 1)]) (.cons p2 (.cons p181 (.cons p1303 .nil))) (by decide +kernel)
private theorem p6248902753 : Nat.Prime 6248902753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (23, 1), (943373, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p943373 .nil)))) (by decide +kernel)
private theorem row19761 : Covered 19761 19762 :=
  one (certified_pair (j:=19761) (d:=255) p6248902243 p6248902753 (by decide +kernel))
private theorem p22319767 : Nat.Prime 22319767 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (7, 1), (137, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p431 .nil))))) (by decide +kernel)
private theorem p6249534761 : Nat.Prime 6249534761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (22319767, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22319767 .nil)))) (by decide +kernel)
private theorem p33203 : Nat.Prime 33203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1277, 1)]) (.cons p2 (.cons p13 (.cons p1277 .nil))) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p94111 : Nat.Prime 94111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3137 .nil)))) (by decide +kernel)
private theorem p6249535067 : Nat.Prime 6249535067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (33203, 1), (94111, 1)]) (.cons p2 (.cons p33203 (.cons p94111 .nil))) (by decide +kernel)
private theorem row19762 : Covered 19762 19763 :=
  one (certified_pair (j:=19762) (d:=153) p6249534761 p6249535067 (by decide +kernel))
private theorem p210019 : Nat.Prime 210019 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p71 .nil))))) (by decide +kernel)
private theorem p390635341 : Nat.Prime 390635341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (210019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p210019 .nil))))) (by decide +kernel)
private theorem p6250165457 : Nat.Prime 6250165457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (390635341, 1)]) (.cons p2 (.cons p390635341 .nil)) (by decide +kernel)
private theorem p5360351 : Nat.Prime 5360351 :=
  certified_prime (a:=37) (f:=[(2, 1), (5, 2), (47, 1), (2281, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p2281 .nil)))) (by decide +kernel)
private theorem p6250169267 : Nat.Prime 6250169267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (5360351, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p5360351 .nil)))) (by decide +kernel)
private theorem row19763 : Covered 19763 19764 :=
  one (certified_pair (j:=19763) (d:=1905) p6250165457 p6250169267 (by decide +kernel))
private theorem p12503 : Nat.Prime 12503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6250799833 : Nat.Prime 6250799833 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (37, 1), (563, 1), (12503, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p563 (.cons p12503 .nil))))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6250799851 : Nat.Prime 6250799851 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (3391, 1), (12289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3391 (.cons p12289 .nil))))) (by decide +kernel)
private theorem row19764 : Covered 19764 19765 :=
  one (certified_pair (j:=19764) (d:=9) p6250799833 p6250799851 (by decide +kernel))
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6251431937 : Nat.Prime 6251431937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 11), (827, 1), (3691, 1)]) (.cons p2 (.cons p827 (.cons p3691 .nil))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p6251432771 : Nat.Prime 6251432771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (41, 1), (311, 1), (4457, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p311 (.cons p4457 .nil)))))) (by decide +kernel)
private theorem row19765 : Covered 19765 19766 :=
  one (certified_pair (j:=19765) (d:=417) p6251431937 p6251432771 (by decide +kernel))
private theorem p20980081 : Nat.Prime 20980081 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 3), (5, 1), (11, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p883 .nil))))) (by decide +kernel)
private theorem p6252064139 : Nat.Prime 6252064139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (149, 1), (20980081, 1)]) (.cons p2 (.cons p149 (.cons p20980081 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p80651 : Nat.Prime 80651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1613, 1)]) (.cons p2 (.cons p5 (.cons p1613 .nil))) (by decide +kernel)
private theorem p45971071 : Nat.Prime 45971071 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (80651, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p80651 .nil))))) (by decide +kernel)
private theorem p6252065657 : Nat.Prime 6252065657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (45971071, 1)]) (.cons p2 (.cons p17 (.cons p45971071 .nil))) (by decide +kernel)
private theorem row19766 : Covered 19766 19767 :=
  one (certified_pair (j:=19766) (d:=759) p6252064139 p6252065657 (by decide +kernel))
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p125119 : Nat.Prime 125119 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p6252696907 : Nat.Prime 6252696907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (8329, 1), (125119, 1)]) (.cons p2 (.cons p3 (.cons p8329 (.cons p125119 .nil)))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p246947 : Nat.Prime 246947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (569, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p569 .nil)))) (by decide +kernel)
private theorem p6252698041 : Nat.Prime 6252698041 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (211, 1), (246947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p246947 .nil))))) (by decide +kernel)
private theorem row19767 : Covered 19767 19768 :=
  one (certified_pair (j:=19767) (d:=567) p6252696907 p6252698041 (by decide +kernel))
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6253329611 : Nat.Prime 6253329611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (31, 1), (43, 1), (3877, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p43 (.cons p3877 .nil)))))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6253330553 : Nat.Prime 6253330553 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 1), (29, 1), (1103, 1), (3491, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1103 (.cons p3491 .nil))))) (by decide +kernel)
private theorem row19768 : Covered 19768 19769 :=
  one (certified_pair (j:=19768) (d:=471) p6253329611 p6253330553 (by decide +kernel))
private theorem p64109 : Nat.Prime 64109 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6667337 : Nat.Prime 6667337 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (64109, 1)]) (.cons p2 (.cons p13 (.cons p64109 .nil))) (by decide +kernel)
private theorem p6253962107 : Nat.Prime 6253962107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (67, 1), (6667337, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p6667337 .nil)))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p127507 : Nat.Prime 127507 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (79, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p269 .nil)))) (by decide +kernel)
private theorem p6253963337 : Nat.Prime 6253963337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (6131, 1), (127507, 1)]) (.cons p2 (.cons p6131 (.cons p127507 .nil))) (by decide +kernel)
private theorem row19769 : Covered 19769 19770 :=
  one (certified_pair (j:=19769) (d:=615) p6253962107 p6253963337 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p17972971 : Nat.Prime 17972971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (173, 1), (3463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p3463 .nil))))) (by decide +kernel)
private theorem p6254593909 : Nat.Prime 6254593909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (17972971, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p17972971 .nil)))) (by decide +kernel)
private theorem p9001 : Nat.Prime 9001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6254596879 : Nat.Prime 6254596879 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (647, 1), (9001, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p647 (.cons p9001 .nil))))) (by decide +kernel)
private theorem row19770 : Covered 19770 19771 :=
  one (certified_pair (j:=19770) (d:=1485) p6254593909 p6254596879 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p195427 : Nat.Prime 195427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p6255227417 : Nat.Prime 6255227417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4001, 1), (195427, 1)]) (.cons p2 (.cons p4001 (.cons p195427 .nil))) (by decide +kernel)
private theorem p29881 : Nat.Prime 29881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p6255228779 : Nat.Prime 6255228779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (131, 1), (29881, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p131 (.cons p29881 .nil))))) (by decide +kernel)
private theorem row19771 : Covered 19771 19772 :=
  one (certified_pair (j:=19771) (d:=681) p6255227417 p6255228779 (by decide +kernel))
private theorem p45998971 : Nat.Prime 45998971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (173, 1), (8863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p8863 .nil))))) (by decide +kernel)
private theorem p6255860057 : Nat.Prime 6255860057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (45998971, 1)]) (.cons p2 (.cons p17 (.cons p45998971 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p625586161 : Nat.Prime 625586161 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (619, 1), (4211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p619 (.cons p4211 .nil))))) (by decide +kernel)
private theorem p6255861611 : Nat.Prime 6255861611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (625586161, 1)]) (.cons p2 (.cons p5 (.cons p625586161 .nil))) (by decide +kernel)
private theorem row19772 : Covered 19772 19773 :=
  one (certified_pair (j:=19772) (d:=777) p6255860057 p6255861611 (by decide +kernel))
private theorem p6997 : Nat.Prime 6997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6256493497 : Nat.Prime 6256493497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (1129, 1), (6997, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1129 (.cons p6997 .nil))))) (by decide +kernel)
private theorem p254329 : Nat.Prime 254329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (10597, 1)]) (.cons p2 (.cons p3 (.cons p10597 .nil))) (by decide +kernel)
private theorem p20854979 : Nat.Prime 20854979 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (254329, 1)]) (.cons p2 (.cons p41 (.cons p254329 .nil))) (by decide +kernel)
private theorem p1042748951 : Nat.Prime 1042748951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (20854979, 1)]) (.cons p2 (.cons p5 (.cons p20854979 .nil))) (by decide +kernel)
private theorem p6256493707 : Nat.Prime 6256493707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1042748951, 1)]) (.cons p2 (.cons p3 (.cons p1042748951 .nil))) (by decide +kernel)
private theorem row19773 : Covered 19773 19774 :=
  one (certified_pair (j:=19773) (d:=105) p6256493497 p6256493707 (by decide +kernel))
private theorem p62873 : Nat.Prime 62873 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (271, 1)]) (.cons p2 (.cons p29 (.cons p271 .nil))) (by decide +kernel)
private theorem p1257461 : Nat.Prime 1257461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (62873, 1)]) (.cons p2 (.cons p5 (.cons p62873 .nil))) (by decide +kernel)
private theorem p6257125937 : Nat.Prime 6257125937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (311, 1), (1257461, 1)]) (.cons p2 (.cons p311 (.cons p1257461 .nil))) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p3128563433 : Nat.Prime 3128563433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1), (367, 1), (5953, 1)]) (.cons p2 (.cons p179 (.cons p367 (.cons p5953 .nil)))) (by decide +kernel)
private theorem p6257126867 : Nat.Prime 6257126867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3128563433, 1)]) (.cons p2 (.cons p3128563433 .nil)) (by decide +kernel)
private theorem row19774 : Covered 19774 19775 :=
  one (certified_pair (j:=19774) (d:=465) p6257125937 p6257126867 (by decide +kernel))
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4297, 1)]) (.cons p2 (.cons p4297 .nil)) (by decide +kernel)
private theorem p15882637 : Nat.Prime 15882637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (17189, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17189 .nil))))) (by decide +kernel)
private theorem p6257758979 : Nat.Prime 6257758979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (197, 1), (15882637, 1)]) (.cons p2 (.cons p197 (.cons p15882637 .nil))) (by decide +kernel)
private theorem p6257759489 : Nat.Prime 6257759489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (1787, 1), (13679, 1)]) (.cons p2 (.cons p1787 (.cons p13679 .nil))) (by decide +kernel)
private theorem row19775 : Covered 19775 19776 :=
  one (certified_pair (j:=19775) (d:=255) p6257758979 p6257759489 (by decide +kernel))
private theorem p1979251 : Nat.Prime 1979251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p6258391663 : Nat.Prime 6258391663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (1979251, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p1979251 .nil))))) (by decide +kernel)
private theorem p8278297 : Nat.Prime 8278297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 3), (157, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p157 .nil)))) (by decide +kernel)
private theorem p6258392533 : Nat.Prime 6258392533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (8278297, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8278297 .nil)))) (by decide +kernel)
private theorem row19776 : Covered 19776 19777 :=
  one (certified_pair (j:=19776) (d:=435) p6258391663 p6258392533 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p568279 : Nat.Prime 568279 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (131, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p241 .nil)))) (by decide +kernel)
private theorem p6259024907 : Nat.Prime 6259024907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5507, 1), (568279, 1)]) (.cons p2 (.cons p5507 (.cons p568279 .nil))) (by decide +kernel)
private theorem p6259025081 : Nat.Prime 6259025081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 2), (37, 1), (4993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p37 (.cons p4993 .nil)))))) (by decide +kernel)
private theorem row19777 : Covered 19777 19778 :=
  one (certified_pair (j:=19777) (d:=87) p6259024907 p6259025081 (by decide +kernel))
private theorem p6259657727 : Nat.Prime 6259657727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (467, 1), (643, 1), (1489, 1)]) (.cons p2 (.cons p7 (.cons p467 (.cons p643 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p2117611 : Nat.Prime 2117611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p6259658117 : Nat.Prime 6259658117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (739, 1), (2117611, 1)]) (.cons p2 (.cons p739 (.cons p2117611 .nil))) (by decide +kernel)
private theorem row19778 : Covered 19778 19779 :=
  one (certified_pair (j:=19778) (d:=195) p6259657727 p6259658117 (by decide +kernel))
private theorem p19139 : Nat.Prime 19139 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1367, 1)]) (.cons p2 (.cons p7 (.cons p1367 .nil))) (by decide +kernel)
private theorem p13550413 : Nat.Prime 13550413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (19139, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p19139 .nil)))) (by decide +kernel)
private theorem p6260290807 : Nat.Prime 6260290807 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13550413, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13550413 .nil))))) (by decide +kernel)
private theorem p57965657 : Nat.Prime 57965657 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (19, 1), (157, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p157 (.cons p347 .nil))))) (by decide +kernel)
private theorem p6260290957 : Nat.Prime 6260290957 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (57965657, 1)]) (.cons p2 (.cons p3 (.cons p57965657 .nil))) (by decide +kernel)
private theorem row19779 : Covered 19779 19780 :=
  one (certified_pair (j:=19779) (d:=75) p6260290807 p6260290957 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6260923469 : Nat.Prime 6260923469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (863, 1), (1223, 1), (1483, 1)]) (.cons p2 (.cons p863 (.cons p1223 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p6126149 : Nat.Prime 6126149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (331, 1), (661, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p661 .nil)))) (by decide +kernel)
private theorem p6260924279 : Nat.Prime 6260924279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (73, 1), (6126149, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p6126149 .nil)))) (by decide +kernel)
private theorem row19780 : Covered 19780 19781 :=
  one (certified_pair (j:=19780) (d:=405) p6260923469 p6260924279 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p755861 : Nat.Prime 755861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (5399, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5399 .nil)))) (by decide +kernel)
private theorem p1511723 : Nat.Prime 1511723 :=
  certified_prime (a:=2) (f:=[(2, 1), (755861, 1)]) (.cons p2 (.cons p755861 .nil)) (by decide +kernel)
private theorem p6261556667 : Nat.Prime 6261556667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (109, 1), (1511723, 1)]) (.cons p2 (.cons p19 (.cons p109 (.cons p1511723 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p15359 : Nat.Prime 15359 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (1097, 1)]) (.cons p2 (.cons p7 (.cons p1097 .nil))) (by decide +kernel)
private theorem p782694641 : Nat.Prime 782694641 :=
  certified_prime (a:=29) (f:=[(2, 4), (5, 1), (7, 2), (13, 1), (15359, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p15359 .nil))))) (by decide +kernel)
private theorem p6261557129 : Nat.Prime 6261557129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (782694641, 1)]) (.cons p2 (.cons p782694641 .nil)) (by decide +kernel)
private theorem row19781 : Covered 19781 19782 :=
  one (certified_pair (j:=19781) (d:=231) p6261556667 p6261557129 (by decide +kernel))
private theorem p4385287 : Nat.Prime 4385287 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (17, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p281 .nil)))) (by decide +kernel)
private theorem p6262189837 : Nat.Prime 6262189837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (4385287, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p4385287 .nil))))) (by decide +kernel)
private theorem p322627 : Nat.Prime 322627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p6262190071 : Nat.Prime 6262190071 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (647, 1), (322627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 (.cons p322627 .nil))))) (by decide +kernel)
private theorem row19782 : Covered 19782 19783 :=
  one (certified_pair (j:=19782) (d:=117) p6262189837 p6262190071 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p483541 : Nat.Prime 483541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (8059, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8059 .nil)))) (by decide +kernel)
private theorem p6262823033 : Nat.Prime 6262823033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1619, 1), (483541, 1)]) (.cons p2 (.cons p1619 (.cons p483541 .nil))) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p367321 : Nat.Prime 367321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3061 .nil)))) (by decide +kernel)
private theorem p6262823051 : Nat.Prime 6262823051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (31, 1), (367321, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p367321 .nil))))) (by decide +kernel)
private theorem row19783 : Covered 19783 19784 :=
  one (certified_pair (j:=19783) (d:=9) p6262823033 p6262823051 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p313172803 : Nat.Prime 313172803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1861, 1), (9349, 1)]) (.cons p2 (.cons p3 (.cons p1861 (.cons p9349 .nil)))) (by decide +kernel)
private theorem p3131728031 : Nat.Prime 3131728031 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (313172803, 1)]) (.cons p2 (.cons p5 (.cons p313172803 .nil))) (by decide +kernel)
private theorem p6263456063 : Nat.Prime 6263456063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3131728031, 1)]) (.cons p2 (.cons p3131728031 .nil)) (by decide +kernel)
private theorem p5908921 : Nat.Prime 5908921 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p1201 .nil))))) (by decide +kernel)
private theorem p6263456261 : Nat.Prime 6263456261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (5908921, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p5908921 .nil)))) (by decide +kernel)
private theorem row19784 : Covered 19784 19785 :=
  one (certified_pair (j:=19784) (d:=99) p6263456063 p6263456261 (by decide +kernel))
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p69600991 : Nat.Prime 69600991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (23, 1), (5309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p5309 .nil)))))) (by decide +kernel)
private theorem p6264089191 : Nat.Prime 6264089191 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (69600991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p69600991 .nil)))) (by decide +kernel)
private theorem p6264089437 : Nat.Prime 6264089437 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (151, 1), (10837, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p151 (.cons p10837 .nil)))))) (by decide +kernel)
private theorem row19785 : Covered 19785 19786 :=
  one (certified_pair (j:=19785) (d:=123) p6264089191 p6264089437 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6264722033 : Nat.Prime 6264722033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (103, 1), (937, 1), (4057, 1)]) (.cons p2 (.cons p103 (.cons p937 (.cons p4057 .nil)))) (by decide +kernel)
private theorem p14629 : Nat.Prime 14629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p3132361481 : Nat.Prime 3132361481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (101, 1), (14629, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p101 (.cons p14629 .nil))))) (by decide +kernel)
private theorem p6264722963 : Nat.Prime 6264722963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3132361481, 1)]) (.cons p2 (.cons p3132361481 .nil)) (by decide +kernel)
private theorem row19786 : Covered 19786 19787 :=
  one (certified_pair (j:=19786) (d:=465) p6264722033 p6264722963 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12437 : Nat.Prime 12437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3109, 1)]) (.cons p2 (.cons p3109 .nil)) (by decide +kernel)
private theorem p74623 : Nat.Prime 74623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12437, 1)]) (.cons p2 (.cons p3 (.cons p12437 .nil))) (by decide +kernel)
private theorem p746231 : Nat.Prime 746231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (74623, 1)]) (.cons p2 (.cons p5 (.cons p74623 .nil))) (by decide +kernel)
private theorem p6265355477 : Nat.Prime 6265355477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2099, 1), (746231, 1)]) (.cons p2 (.cons p2099 (.cons p746231 .nil))) (by decide +kernel)
private theorem p14831 : Nat.Prime 14831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1483, 1)]) (.cons p2 (.cons p5 (.cons p1483 .nil))) (by decide +kernel)
private theorem p6265355951 : Nat.Prime 6265355951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (71, 1), (14831, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p71 (.cons p14831 .nil)))))) (by decide +kernel)
private theorem row19787 : Covered 19787 19788 :=
  one (certified_pair (j:=19787) (d:=237) p6265355477 p6265355951 (by decide +kernel))
private theorem p174055247 : Nat.Prime 174055247 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1), (709, 1), (937, 1)]) (.cons p2 (.cons p131 (.cons p709 (.cons p937 .nil)))) (by decide +kernel)
private theorem p6265988893 : Nat.Prime 6265988893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (174055247, 1)]) (.cons p2 (.cons p3 (.cons p174055247 .nil))) (by decide +kernel)
private theorem p1755179 : Nat.Prime 1755179 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (8689, 1)]) (.cons p2 (.cons p101 (.cons p8689 .nil))) (by decide +kernel)
private theorem p6265989031 : Nat.Prime 6265989031 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (1755179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p1755179 .nil)))))) (by decide +kernel)
private theorem row19788 : Covered 19788 19789 :=
  one (certified_pair (j:=19788) (d:=69) p6265988893 p6265989031 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p1566655513 : Nat.Prime 1566655513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (421, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p421 (.cons p3299 .nil))))) (by decide +kernel)
private theorem p6266622053 : Nat.Prime 6266622053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1566655513, 1)]) (.cons p2 (.cons p1566655513 .nil)) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p626662243 : Nat.Prime 626662243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4889, 1), (7121, 1)]) (.cons p2 (.cons p3 (.cons p4889 (.cons p7121 .nil)))) (by decide +kernel)
private theorem p6266622431 : Nat.Prime 6266622431 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (626662243, 1)]) (.cons p2 (.cons p5 (.cons p626662243 .nil))) (by decide +kernel)
private theorem row19789 : Covered 19789 19790 :=
  one (certified_pair (j:=19789) (d:=189) p6266622053 p6266622431 (by decide +kernel))
private theorem p255869 : Nat.Prime 255869 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (1361, 1)]) (.cons p2 (.cons p47 (.cons p1361 .nil))) (by decide +kernel)
private theorem p6267255287 : Nat.Prime 6267255287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (331, 1), (255869, 1)]) (.cons p2 (.cons p37 (.cons p331 (.cons p255869 .nil)))) (by decide +kernel)
private theorem p6267255821 : Nat.Prime 6267255821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (1913, 1), (3343, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1913 (.cons p3343 .nil))))) (by decide +kernel)
private theorem row19790 : Covered 19790 19791 :=
  one (certified_pair (j:=19790) (d:=267) p6267255287 p6267255821 (by decide +kernel))
private theorem p19469 : Nat.Prime 19469 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (157, 1)]) (.cons p2 (.cons p31 (.cons p157 .nil))) (by decide +kernel)
private theorem p53657 : Nat.Prime 53657 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (353, 1)]) (.cons p2 (.cons p19 (.cons p353 .nil))) (by decide +kernel)
private theorem p6267888799 : Nat.Prime 6267888799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (19469, 1), (53657, 1)]) (.cons p2 (.cons p3 (.cons p19469 (.cons p53657 .nil)))) (by decide +kernel)
private theorem p540149 : Nat.Prime 540149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (101, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p191 .nil)))) (by decide +kernel)
private theorem p6267888997 : Nat.Prime 6267888997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (967, 1), (540149, 1)]) (.cons p2 (.cons p3 (.cons p967 (.cons p540149 .nil)))) (by decide +kernel)
private theorem row19791 : Covered 19791 19792 :=
  one (certified_pair (j:=19791) (d:=99) p6267888799 p6267888997 (by decide +kernel))
private theorem p18329 : Nat.Prime 18329 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p1649611 : Nat.Prime 1649611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (18329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18329 .nil)))) (by decide +kernel)
private theorem p164961101 : Nat.Prime 164961101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1649611, 1)]) (.cons p2 (.cons p5 (.cons p1649611 .nil))) (by decide +kernel)
private theorem p6268521839 : Nat.Prime 6268521839 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (19, 1), (164961101, 1)]) (.cons p2 (.cons p19 (.cons p164961101 .nil))) (by decide +kernel)
private theorem p81439 : Nat.Prime 81439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p6268522709 : Nat.Prime 6268522709 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (7, 1), (2749, 1), (81439, 1)]) (.cons p2 (.cons p7 (.cons p2749 (.cons p81439 .nil)))) (by decide +kernel)
private theorem row19792 : Covered 19792 19793 :=
  one (certified_pair (j:=19792) (d:=435) p6268521839 p6268522709 (by decide +kernel))
private theorem p6269155337 : Nat.Prime 6269155337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (83, 2), (5987, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p5987 .nil)))) (by decide +kernel)
private theorem p15441271 : Nat.Prime 15441271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (17, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p6269156027 : Nat.Prime 6269156027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (15441271, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p15441271 .nil)))) (by decide +kernel)
private theorem row19793 : Covered 19793 19794 :=
  one (certified_pair (j:=19793) (d:=345) p6269155337 p6269156027 (by decide +kernel))
private theorem p522482413 : Nat.Prime 522482413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1429, 1), (30469, 1)]) (.cons p2 (.cons p3 (.cons p1429 (.cons p30469 .nil)))) (by decide +kernel)
private theorem p6269788957 : Nat.Prime 6269788957 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (522482413, 1)]) (.cons p2 (.cons p3 (.cons p522482413 .nil))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p4300267 : Nat.Prime 4300267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (4397, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p4397 .nil)))) (by decide +kernel)
private theorem p6269789287 : Nat.Prime 6269789287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 6), (4300267, 1)]) (.cons p2 (.cons p3 (.cons p4300267 .nil))) (by decide +kernel)
private theorem row19794 : Covered 19794 19795 :=
  one (certified_pair (j:=19794) (d:=165) p6269788957 p6269789287 (by decide +kernel))
private theorem p6270422429 : Nat.Prime 6270422429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (149, 1), (1009, 1), (10427, 1)]) (.cons p2 (.cons p149 (.cons p1009 (.cons p10427 .nil)))) (by decide +kernel)
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p664099 : Nat.Prime 664099 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (151, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p733 .nil)))) (by decide +kernel)
private theorem p6270422759 : Nat.Prime 6270422759 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (4721, 1), (664099, 1)]) (.cons p2 (.cons p4721 (.cons p664099 .nil))) (by decide +kernel)
private theorem row19795 : Covered 19795 19796 :=
  one (certified_pair (j:=19795) (d:=165) p6270422429 p6270422759 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7529 : Nat.Prime 7529 :=
  certified_prime (a:=3) (f:=[(2, 3), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p285047941 : Nat.Prime 285047941 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (631, 1), (7529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p631 (.cons p7529 .nil))))) (by decide +kernel)
private theorem p6271054703 : Nat.Prime 6271054703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (285047941, 1)]) (.cons p2 (.cons p11 (.cons p285047941 .nil))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6271057493 : Nat.Prime 6271057493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (113, 1), (311, 1), (6373, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p311 (.cons p6373 .nil))))) (by decide +kernel)
private theorem row19796 : Covered 19796 19797 :=
  one (certified_pair (j:=19796) (d:=1395) p6271054703 p6271057493 (by decide +kernel))
private theorem p23228479 : Nat.Prime 23228479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (29, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p6271689331 : Nat.Prime 6271689331 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (23228479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23228479 .nil)))) (by decide +kernel)
private theorem p6876853 : Nat.Prime 6876853 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (47, 1), (89, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p89 (.cons p137 .nil))))) (by decide +kernel)
private theorem p6271689937 : Nat.Prime 6271689937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (6876853, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6876853 .nil)))) (by decide +kernel)
private theorem row19797 : Covered 19797 19798 :=
  one (certified_pair (j:=19797) (d:=303) p6271689331 p6271689937 (by decide +kernel))
private theorem p1568080783 : Nat.Prime 1568080783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (17, 1), (439, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p439 (.cons p1297 .nil))))) (by decide +kernel)
private theorem p6272323133 : Nat.Prime 6272323133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1568080783, 1)]) (.cons p2 (.cons p1568080783 .nil)) (by decide +kernel)
private theorem p203713 : Nat.Prime 203713 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p6272323271 : Nat.Prime 6272323271 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (3079, 1), (203713, 1)]) (.cons p2 (.cons p5 (.cons p3079 (.cons p203713 .nil)))) (by decide +kernel)
private theorem row19798 : Covered 19798 19799 :=
  one (certified_pair (j:=19798) (d:=69) p6272323133 p6272323271 (by decide +kernel))
private theorem p4261519 : Nat.Prime 4261519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (53, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p17046077 : Nat.Prime 17046077 :=
  certified_prime (a:=2) (f:=[(2, 2), (4261519, 1)]) (.cons p2 (.cons p4261519 .nil)) (by decide +kernel)
private theorem p6272956337 : Nat.Prime 6272956337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (23, 1), (17046077, 1)]) (.cons p2 (.cons p23 (.cons p17046077 .nil))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p6272957267 : Nat.Prime 6272957267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (179, 1), (1583, 1), (11069, 1)]) (.cons p2 (.cons p179 (.cons p1583 (.cons p11069 .nil)))) (by decide +kernel)
private theorem row19799 : Covered 19799 19800 :=
  one (certified_pair (j:=19799) (d:=465) p6272956337 p6272957267 (by decide +kernel))
private theorem p18911 : Nat.Prime 18911 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p113467 : Nat.Prime 113467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18911, 1)]) (.cons p2 (.cons p3 (.cons p18911 .nil))) (by decide +kernel)
private theorem p6273590431 : Nat.Prime 6273590431 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (97, 1), (113467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p97 (.cons p113467 .nil)))))) (by decide +kernel)
private theorem p6273590437 : Nat.Prime 6273590437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (43, 2), (307, 2)]) (.cons p2 (.cons p3 (.cons p43 (.cons p307 .nil)))) (by decide +kernel)
private theorem row19800 : Covered 19800 19801 :=
  one (certified_pair (j:=19800) (d:=3) p6273590431 p6273590437 (by decide +kernel))
private theorem p5513377 : Nat.Prime 5513377 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (23, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p227 .nil))))) (by decide +kernel)
private theorem p6274223027 : Nat.Prime 6274223027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (569, 1), (5513377, 1)]) (.cons p2 (.cons p569 (.cons p5513377 .nil))) (by decide +kernel)
private theorem p6274225169 : Nat.Prime 6274225169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (29, 1), (89, 1), (137, 1), (1109, 1)]) (.cons p2 (.cons p29 (.cons p89 (.cons p137 (.cons p1109 .nil))))) (by decide +kernel)
private theorem row19801 : Covered 19801 19802 :=
  one (certified_pair (j:=19801) (d:=1071) p6274223027 p6274225169 (by decide +kernel))
private theorem p4673 : Nat.Prime 4673 :=
  certified_prime (a:=3) (f:=[(2, 6), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p6274857671 : Nat.Prime 6274857671 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (2857, 1), (4673, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p2857 (.cons p4673 .nil))))) (by decide +kernel)
private theorem p43093 : Nat.Prime 43093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6274857917 : Nat.Prime 6274857917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (617, 1), (43093, 1)]) (.cons p2 (.cons p59 (.cons p617 (.cons p43093 .nil)))) (by decide +kernel)
private theorem row19802 : Covered 19802 19803 :=
  one (certified_pair (j:=19802) (d:=123) p6274857671 p6274857917 (by decide +kernel))
private theorem p348638387 : Nat.Prime 348638387 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1), (197, 1), (281, 1)]) (.cons p2 (.cons p47 (.cons p67 (.cons p197 (.cons p281 .nil))))) (by decide +kernel)
private theorem p6275490967 : Nat.Prime 6275490967 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (348638387, 1)]) (.cons p2 (.cons p3 (.cons p348638387 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p1589537 : Nat.Prime 1589537 :=
  certified_prime (a:=5) (f:=[(2, 5), (13, 1), (3821, 1)]) (.cons p2 (.cons p13 (.cons p3821 .nil))) (by decide +kernel)
private theorem p6275492077 : Nat.Prime 6275492077 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (47, 1), (1589537, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p1589537 .nil))))) (by decide +kernel)
private theorem row19803 : Covered 19803 19804 :=
  one (certified_pair (j:=19803) (d:=555) p6275490967 p6275492077 (by decide +kernel))
private theorem p23857 : Nat.Prime 23857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p381713 : Nat.Prime 381713 :=
  certified_prime (a:=3) (f:=[(2, 4), (23857, 1)]) (.cons p2 (.cons p23857 .nil)) (by decide +kernel)
private theorem p6276125147 : Nat.Prime 6276125147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (8221, 1), (381713, 1)]) (.cons p2 (.cons p8221 (.cons p381713 .nil))) (by decide +kernel)
private theorem p419527 : Nat.Prime 419527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (17, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p457 .nil)))) (by decide +kernel)
private theorem p4195271 : Nat.Prime 4195271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (419527, 1)]) (.cons p2 (.cons p5 (.cons p419527 .nil))) (by decide +kernel)
private theorem p6276125417 : Nat.Prime 6276125417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (11, 1), (17, 1), (4195271, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p4195271 .nil)))) (by decide +kernel)
private theorem row19804 : Covered 19804 19805 :=
  one (certified_pair (j:=19804) (d:=135) p6276125147 p6276125417 (by decide +kernel))
private theorem p14543 : Nat.Prime 14543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p661 .nil))) (by decide +kernel)
private theorem p6276758801 : Nat.Prime 6276758801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (13, 1), (83, 1), (14543, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p14543 .nil))))) (by decide +kernel)
private theorem p1290983 : Nat.Prime 1290983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (83, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p83 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6276759347 : Nat.Prime 6276759347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (1290983, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p1290983 .nil))))) (by decide +kernel)
private theorem row19805 : Covered 19805 19806 :=
  one (certified_pair (j:=19805) (d:=273) p6276758801 p6276759347 (by decide +kernel))
private theorem p6277392637 : Nat.Prime 6277392637 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (61, 1), (97, 1), (211, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p97 (.cons p211 (.cons p419 .nil)))))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p31657 : Nat.Prime 31657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p33049 : Nat.Prime 33049 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 5), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p6277393159 : Nat.Prime 6277393159 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31657, 1), (33049, 1)]) (.cons p2 (.cons p3 (.cons p31657 (.cons p33049 .nil)))) (by decide +kernel)
private theorem row19806 : Covered 19806 19807 :=
  one (certified_pair (j:=19806) (d:=261) p6277392637 p6277393159 (by decide +kernel))
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p6278026241 : Nat.Prime 6278026241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (5, 1), (97, 1), (12641, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p12641 .nil)))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p40759 : Nat.Prime 40759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p6793 .nil))) (by decide +kernel)
private theorem p448430519 : Nat.Prime 448430519 :=
  certified_prime (a:=11) (f:=[(2, 1), (5501, 1), (40759, 1)]) (.cons p2 (.cons p5501 (.cons p40759 .nil))) (by decide +kernel)
private theorem p6278027267 : Nat.Prime 6278027267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (448430519, 1)]) (.cons p2 (.cons p7 (.cons p448430519 .nil))) (by decide +kernel)
private theorem row19807 : Covered 19807 19808 :=
  one (certified_pair (j:=19807) (d:=513) p6278026241 p6278027267 (by decide +kernel))
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p6278660321 : Nat.Prime 6278660321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (17, 1), (233, 1), (9907, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p233 (.cons p9907 .nil))))) (by decide +kernel)
private theorem p9152567 : Nat.Prime 9152567 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (107, 1), (2251, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p6278660963 : Nat.Prime 6278660963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 3), (9152567, 1)]) (.cons p2 (.cons p7 (.cons p9152567 .nil))) (by decide +kernel)
private theorem row19808 : Covered 19808 19809 :=
  one (certified_pair (j:=19808) (d:=321) p6278660321 p6278660963 (by decide +kernel))
private theorem p213887 : Nat.Prime 213887 :=
  certified_prime (a:=5) (f:=[(2, 1), (229, 1), (467, 1)]) (.cons p2 (.cons p229 (.cons p467 .nil))) (by decide +kernel)
private theorem p6279294547 : Nat.Prime 6279294547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (233, 1), (213887, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 (.cons p213887 .nil))))) (by decide +kernel)
private theorem p130818637 : Nat.Prime 130818637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (31, 1), (71, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p71 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p6279294577 : Nat.Prime 6279294577 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (130818637, 1)]) (.cons p2 (.cons p3 (.cons p130818637 .nil))) (by decide +kernel)
private theorem row19809 : Covered 19809 19810 :=
  one (certified_pair (j:=19809) (d:=15) p6279294547 p6279294577 (by decide +kernel))
private theorem p10939 : Nat.Prime 10939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p109391 : Nat.Prime 109391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (10939, 1)]) (.cons p2 (.cons p5 (.cons p10939 .nil))) (by decide +kernel)
private theorem p656347 : Nat.Prime 656347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (109391, 1)]) (.cons p2 (.cons p3 (.cons p109391 .nil))) (by decide +kernel)
private theorem p6279928097 : Nat.Prime 6279928097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13, 1), (23, 1), (656347, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p656347 .nil)))) (by decide +kernel)
private theorem p18199 : Nat.Prime 18199 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p6279928931 : Nat.Prime 6279928931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (3137, 1), (18199, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3137 (.cons p18199 .nil))))) (by decide +kernel)
private theorem row19810 : Covered 19810 19811 :=
  one (certified_pair (j:=19810) (d:=417) p6279928097 p6279928931 (by decide +kernel))
private theorem p797633 : Nat.Prime 797633 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 2), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p6280562243 : Nat.Prime 6280562243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (127, 1), (797633, 1)]) (.cons p2 (.cons p31 (.cons p127 (.cons p797633 .nil)))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p1851581 : Nat.Prime 1851581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (2153, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2153 .nil)))) (by decide +kernel)
private theorem p6280562753 : Nat.Prime 6280562753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (53, 1), (1851581, 1)]) (.cons p2 (.cons p53 (.cons p1851581 .nil))) (by decide +kernel)
private theorem row19811 : Covered 19811 19812 :=
  one (certified_pair (j:=19811) (d:=255) p6280562243 p6280562753 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p172097 : Nat.Prime 172097 :=
  certified_prime (a:=3) (f:=[(2, 6), (2689, 1)]) (.cons p2 (.cons p2689 .nil)) (by decide +kernel)
private theorem p6281196307 : Nat.Prime 6281196307 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (79, 1), (172097, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p79 (.cons p172097 .nil)))))) (by decide +kernel)
private theorem p37549 : Nat.Prime 37549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p6281196721 : Nat.Prime 6281196721 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (41, 1), (37549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p37549 .nil)))))) (by decide +kernel)
private theorem row19812 : Covered 19812 19813 :=
  one (certified_pair (j:=19812) (d:=207) p6281196307 p6281196721 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p6281830193 : Nat.Prime 6281830193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 3), (97, 1), (3041, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p3041 .nil)))) (by decide +kernel)
private theorem p6281830931 : Nat.Prime 6281830931 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (83, 1), (89, 1), (277, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p89 (.cons p277 (.cons p307 .nil)))))) (by decide +kernel)
private theorem row19813 : Covered 19813 19814 :=
  one (certified_pair (j:=19813) (d:=369) p6281830193 p6281830931 (by decide +kernel))
private theorem p60733 : Nat.Prime 60733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p6282464453 : Nat.Prime 6282464453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (2351, 1), (60733, 1)]) (.cons p2 (.cons p11 (.cons p2351 (.cons p60733 .nil)))) (by decide +kernel)
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p368689 : Nat.Prime 368689 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (7681, 1)]) (.cons p2 (.cons p3 (.cons p7681 .nil))) (by decide +kernel)
private theorem p1474757 : Nat.Prime 1474757 :=
  certified_prime (a:=2) (f:=[(2, 2), (368689, 1)]) (.cons p2 (.cons p368689 .nil)) (by decide +kernel)
private theorem p628246483 : Nat.Prime 628246483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (1474757, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1474757 .nil)))) (by decide +kernel)
private theorem p6282464831 : Nat.Prime 6282464831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (628246483, 1)]) (.cons p2 (.cons p5 (.cons p628246483 .nil))) (by decide +kernel)
private theorem row19814 : Covered 19814 19815 :=
  one (certified_pair (j:=19814) (d:=189) p6282464453 p6282464831 (by decide +kernel))
private theorem p20533 : Nat.Prime 20533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p6283098001 : Nat.Prime 6283098001 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (5, 3), (17, 1), (20533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p20533 .nil))))) (by decide +kernel)
private theorem p40343 : Nat.Prime 40343 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (877, 1)]) (.cons p2 (.cons p23 (.cons p877 .nil))) (by decide +kernel)
private theorem p6283099507 : Nat.Prime 6283099507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (257, 1), (40343, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p257 (.cons p40343 .nil))))) (by decide +kernel)
private theorem row19815 : Covered 19815 19816 :=
  one (certified_pair (j:=19815) (d:=753) p6283098001 p6283099507 (by decide +kernel))
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p6283732883 : Nat.Prime 6283732883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (2153, 1), (12263, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2153 (.cons p12263 .nil))))) (by decide +kernel)
private theorem p104561 : Nat.Prime 104561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (1307, 1)]) (.cons p2 (.cons p5 (.cons p1307 .nil))) (by decide +kernel)
private theorem p209123 : Nat.Prime 209123 :=
  certified_prime (a:=2) (f:=[(2, 1), (104561, 1)]) (.cons p2 (.cons p104561 .nil)) (by decide +kernel)
private theorem p1254739 : Nat.Prime 1254739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (209123, 1)]) (.cons p2 (.cons p3 (.cons p209123 .nil))) (by decide +kernel)
private theorem p6283732913 : Nat.Prime 6283732913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (313, 1), (1254739, 1)]) (.cons p2 (.cons p313 (.cons p1254739 .nil))) (by decide +kernel)
private theorem row19816 : Covered 19816 19817 :=
  one (certified_pair (j:=19816) (d:=15) p6283732883 p6283732913 (by decide +kernel))
private theorem p71413261 : Nat.Prime 71413261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (53, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem p6284366969 : Nat.Prime 6284366969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (71413261, 1)]) (.cons p2 (.cons p11 (.cons p71413261 .nil))) (by decide +kernel)
private theorem p174721 : Nat.Prime 174721 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p2795537 : Nat.Prime 2795537 :=
  certified_prime (a:=3) (f:=[(2, 4), (174721, 1)]) (.cons p2 (.cons p174721 .nil)) (by decide +kernel)
private theorem p3142183589 : Nat.Prime 3142183589 :=
  certified_prime (a:=2) (f:=[(2, 2), (281, 1), (2795537, 1)]) (.cons p2 (.cons p281 (.cons p2795537 .nil))) (by decide +kernel)
private theorem p6284367179 : Nat.Prime 6284367179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3142183589, 1)]) (.cons p2 (.cons p3142183589 .nil)) (by decide +kernel)
private theorem row19817 : Covered 19817 19818 :=
  one (certified_pair (j:=19817) (d:=105) p6284366969 p6284367179 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p142111 : Nat.Prime 142111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p6285001087 : Nat.Prime 6285001087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 5), (7, 1), (13, 1), (142111, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p142111 .nil))))) (by decide +kernel)
private theorem p6285001477 : Nat.Prime 6285001477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (109, 2), (3391, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p3391 .nil))))) (by decide +kernel)
private theorem row19818 : Covered 19818 19819 :=
  one (certified_pair (j:=19818) (d:=195) p6285001087 p6285001477 (by decide +kernel))
private theorem p23623 : Nat.Prime 23623 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 .nil)))) (by decide +kernel)
private theorem p236231 : Nat.Prime 236231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23623, 1)]) (.cons p2 (.cons p5 (.cons p23623 .nil))) (by decide +kernel)
private theorem p785704307 : Nat.Prime 785704307 :=
  certified_prime (a:=2) (f:=[(2, 1), (1663, 1), (236231, 1)]) (.cons p2 (.cons p1663 (.cons p236231 .nil))) (by decide +kernel)
private theorem p6285634457 : Nat.Prime 6285634457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (785704307, 1)]) (.cons p2 (.cons p785704307 .nil)) (by decide +kernel)
private theorem p21323 : Nat.Prime 21323 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1523, 1)]) (.cons p2 (.cons p7 (.cons p1523 .nil))) (by decide +kernel)
private theorem p147391 : Nat.Prime 147391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6285636587 : Nat.Prime 6285636587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (21323, 1), (147391, 1)]) (.cons p2 (.cons p21323 (.cons p147391 .nil))) (by decide +kernel)
private theorem row19819 : Covered 19819 19820 :=
  one (certified_pair (j:=19819) (d:=1065) p6285634457 p6285636587 (by decide +kernel))
private theorem p94847 : Nat.Prime 94847 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (1009, 1)]) (.cons p2 (.cons p47 (.cons p1009 .nil))) (by decide +kernel)
private theorem p6286269467 : Nat.Prime 6286269467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (1069, 1), (94847, 1)]) (.cons p2 (.cons p31 (.cons p1069 (.cons p94847 .nil)))) (by decide +kernel)
private theorem p12088981 : Nat.Prime 12088981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (61, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p367 .nil))))) (by decide +kernel)
private theorem p6286270121 : Nat.Prime 6286270121 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (12088981, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p12088981 .nil)))) (by decide +kernel)
private theorem row19820 : Covered 19820 19821 :=
  one (certified_pair (j:=19820) (d:=327) p6286269467 p6286270121 (by decide +kernel))
private theorem p228881 : Nat.Prime 228881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (2861, 1)]) (.cons p2 (.cons p5 (.cons p2861 .nil))) (by decide +kernel)
private theorem p9613003 : Nat.Prime 9613003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (228881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p228881 .nil)))) (by decide +kernel)
private theorem p6286903963 : Nat.Prime 6286903963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (109, 1), (9613003, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p9613003 .nil)))) (by decide +kernel)
private theorem p6286904233 : Nat.Prime 6286904233 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (17, 1), (157, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p157 (.cons p2003 .nil)))))) (by decide +kernel)
private theorem row19821 : Covered 19821 19822 :=
  one (certified_pair (j:=19821) (d:=135) p6286903963 p6286904233 (by decide +kernel))
private theorem p3592879 : Nat.Prime 3592879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (317, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p1889 .nil)))) (by decide +kernel)
private theorem p6287538251 : Nat.Prime 6287538251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (3592879, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3592879 .nil)))) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p3462301 : Nat.Prime 3462301 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 2), (3847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3847 .nil)))) (by decide +kernel)
private theorem p6287538617 : Nat.Prime 6287538617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (227, 1), (3462301, 1)]) (.cons p2 (.cons p227 (.cons p3462301 .nil))) (by decide +kernel)
private theorem row19822 : Covered 19822 19823 :=
  one (certified_pair (j:=19822) (d:=183) p6287538251 p6287538617 (by decide +kernel))
private theorem p6288172697 : Nat.Prime 6288172697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (853, 1), (971, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p853 (.cons p971 .nil))))) (by decide +kernel)
private theorem p983449 : Nat.Prime 983449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (29, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p157 .nil)))) (by decide +kernel)
private theorem p6288172907 : Nat.Prime 6288172907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (139, 1), (983449, 1)]) (.cons p2 (.cons p23 (.cons p139 (.cons p983449 .nil)))) (by decide +kernel)
private theorem row19823 : Covered 19823 19824 :=
  one (certified_pair (j:=19823) (d:=105) p6288172697 p6288172907 (by decide +kernel))
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p66191 : Nat.Prime 66191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6619, 1)]) (.cons p2 (.cons p5 (.cons p6619 .nil))) (by decide +kernel)
private theorem p6288806911 : Nat.Prime 6288806911 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (3167, 1), (66191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3167 (.cons p66191 .nil))))) (by decide +kernel)
private theorem p278611 : Nat.Prime 278611 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p251 .nil))))) (by decide +kernel)
private theorem p6288807493 : Nat.Prime 6288807493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (19, 1), (278611, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p278611 .nil))))) (by decide +kernel)
private theorem row19824 : Covered 19824 19825 :=
  one (certified_pair (j:=19824) (d:=291) p6288806911 p6288807493 (by decide +kernel))
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p42751 : Nat.Prime 42751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6289441619 : Nat.Prime 6289441619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (4327, 1), (42751, 1)]) (.cons p2 (.cons p17 (.cons p4327 (.cons p42751 .nil)))) (by decide +kernel)
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p8022247 : Nat.Prime 8022247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (9619, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p9619 .nil)))) (by decide +kernel)
private theorem p6289441649 : Nat.Prime 6289441649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 2), (8022247, 1)]) (.cons p2 (.cons p7 (.cons p8022247 .nil))) (by decide +kernel)
private theorem row19825 : Covered 19825 19826 :=
  one (certified_pair (j:=19825) (d:=15) p6289441619 p6289441649 (by decide +kernel))
private theorem p3335141 : Nat.Prime 3335141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (103, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p6290075927 : Nat.Prime 6290075927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (41, 1), (3335141, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p3335141 .nil)))) (by decide +kernel)
private theorem p1064671 : Nat.Prime 1064671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1543 .nil))))) (by decide +kernel)
private theorem p6290076269 : Nat.Prime 6290076269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (211, 1), (1064671, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p1064671 .nil)))) (by decide +kernel)
private theorem row19826 : Covered 19826 19827 :=
  one (certified_pair (j:=19826) (d:=171) p6290075927 p6290076269 (by decide +kernel))
private theorem p43685489 : Nat.Prime 43685489 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (59, 1), (601, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p59 (.cons p601 .nil))))) (by decide +kernel)
private theorem p524225869 : Nat.Prime 524225869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (43685489, 1)]) (.cons p2 (.cons p3 (.cons p43685489 .nil))) (by decide +kernel)
private theorem p6290710429 : Nat.Prime 6290710429 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (524225869, 1)]) (.cons p2 (.cons p3 (.cons p524225869 .nil))) (by decide +kernel)
private theorem p871531 : Nat.Prime 871531 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p6290710759 : Nat.Prime 6290710759 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (401, 1), (871531, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p871531 .nil)))) (by decide +kernel)
private theorem row19827 : Covered 19827 19828 :=
  one (certified_pair (j:=19827) (d:=165) p6290710429 p6290710759 (by decide +kernel))
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p44938177 : Nat.Prime 44938177 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (59, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p3967 .nil)))) (by decide +kernel)
private theorem p3145672391 : Nat.Prime 3145672391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (44938177, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p44938177 .nil)))) (by decide +kernel)
private theorem p6291344783 : Nat.Prime 6291344783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3145672391, 1)]) (.cons p2 (.cons p3145672391 .nil)) (by decide +kernel)
private theorem p893657 : Nat.Prime 893657 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (6571, 1)]) (.cons p2 (.cons p17 (.cons p6571 .nil))) (by decide +kernel)
private theorem p39320909 : Nat.Prime 39320909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (893657, 1)]) (.cons p2 (.cons p11 (.cons p893657 .nil))) (by decide +kernel)
private theorem p314567273 : Nat.Prime 314567273 :=
  certified_prime (a:=3) (f:=[(2, 3), (39320909, 1)]) (.cons p2 (.cons p39320909 .nil)) (by decide +kernel)
private theorem p6291345461 : Nat.Prime 6291345461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (314567273, 1)]) (.cons p2 (.cons p5 (.cons p314567273 .nil))) (by decide +kernel)
private theorem row19828 : Covered 19828 19829 :=
  one (certified_pair (j:=19828) (d:=339) p6291344783 p6291345461 (by decide +kernel))
private theorem p36433 : Nat.Prime 36433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p125839583 : Nat.Prime 125839583 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (157, 1), (36433, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p36433 .nil)))) (by decide +kernel)
private theorem p6291979151 : Nat.Prime 6291979151 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 2), (125839583, 1)]) (.cons p2 (.cons p5 (.cons p125839583 .nil))) (by decide +kernel)
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p6291980213 : Nat.Prime 6291980213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (587, 1), (9337, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p587 (.cons p9337 .nil))))) (by decide +kernel)
private theorem row19829 : Covered 19829 19830 :=
  one (certified_pair (j:=19829) (d:=531) p6291979151 p6291980213 (by decide +kernel))
private theorem p1048769041 : Nat.Prime 1048769041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (601, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p601 (.cons p661 .nil)))))) (by decide +kernel)
private theorem p6292614247 : Nat.Prime 6292614247 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1048769041, 1)]) (.cons p2 (.cons p3 (.cons p1048769041 .nil))) (by decide +kernel)
private theorem p6292614301 : Nat.Prime 6292614301 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (7, 2), (29, 2), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p509 .nil)))))) (by decide +kernel)
private theorem row19830 : Covered 19830 19831 :=
  one (certified_pair (j:=19830) (d:=27) p6292614247 p6292614301 (by decide +kernel))
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p285227 : Nat.Prime 285227 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (8389, 1)]) (.cons p2 (.cons p17 (.cons p8389 .nil))) (by decide +kernel)
private theorem p6293248529 : Nat.Prime 6293248529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (197, 1), (285227, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p285227 .nil)))) (by decide +kernel)
private theorem p143413 : Nat.Prime 143413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p6293249267 : Nat.Prime 6293249267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (593, 1), (143413, 1)]) (.cons p2 (.cons p37 (.cons p593 (.cons p143413 .nil)))) (by decide +kernel)
private theorem row19831 : Covered 19831 19832 :=
  one (certified_pair (j:=19831) (d:=369) p6293248529 p6293249267 (by decide +kernel))
private theorem p42649 : Nat.Prime 42649 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p6293883527 : Nat.Prime 6293883527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (127, 1), (42649, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p127 (.cons p42649 .nil))))) (by decide +kernel)
private theorem p2968813 : Nat.Prime 2968813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p314694179 : Nat.Prime 314694179 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (2968813, 1)]) (.cons p2 (.cons p53 (.cons p2968813 .nil))) (by decide +kernel)
private theorem p6293883581 : Nat.Prime 6293883581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (314694179, 1)]) (.cons p2 (.cons p5 (.cons p314694179 .nil))) (by decide +kernel)
private theorem row19832 : Covered 19832 19833 :=
  one (certified_pair (j:=19832) (d:=27) p6293883527 p6293883581 (by decide +kernel))
private theorem p4163041 : Nat.Prime 4163041 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p116565149 : Nat.Prime 116565149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4163041, 1)]) (.cons p2 (.cons p7 (.cons p4163041 .nil))) (by decide +kernel)
private theorem p6294518047 : Nat.Prime 6294518047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (116565149, 1)]) (.cons p2 (.cons p3 (.cons p116565149 .nil))) (by decide +kernel)
private theorem p27607537 : Nat.Prime 27607537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (29, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p601 .nil))))) (by decide +kernel)
private theorem p6294518437 : Nat.Prime 6294518437 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (27607537, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p27607537 .nil)))) (by decide +kernel)
private theorem row19833 : Covered 19833 19834 :=
  one (certified_pair (j:=19833) (d:=195) p6294518047 p6294518437 (by decide +kernel))
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p416291 : Nat.Prime 416291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p313 .nil))))) (by decide +kernel)
private theorem p6295152503 : Nat.Prime 6295152503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7561, 1), (416291, 1)]) (.cons p2 (.cons p7561 (.cons p416291 .nil))) (by decide +kernel)
private theorem p220573 : Nat.Prime 220573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p557 .nil)))) (by decide +kernel)
private theorem p6295153421 : Nat.Prime 6295153421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (1427, 1), (220573, 1)]) (.cons p2 (.cons p5 (.cons p1427 (.cons p220573 .nil)))) (by decide +kernel)
private theorem row19834 : Covered 19834 19835 :=
  one (certified_pair (j:=19834) (d:=459) p6295152503 p6295153421 (by decide +kernel))
private theorem p11941 : Nat.Prime 11941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p71647 : Nat.Prime 71647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11941, 1)]) (.cons p2 (.cons p3 (.cons p11941 .nil))) (by decide +kernel)
private theorem p286589 : Nat.Prime 286589 :=
  certified_prime (a:=2) (f:=[(2, 2), (71647, 1)]) (.cons p2 (.cons p71647 .nil)) (by decide +kernel)
private theorem p1573946789 : Nat.Prime 1573946789 :=
  certified_prime (a:=2) (f:=[(2, 2), (1373, 1), (286589, 1)]) (.cons p2 (.cons p1373 (.cons p286589 .nil))) (by decide +kernel)
private theorem p3147893579 : Nat.Prime 3147893579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1573946789, 1)]) (.cons p2 (.cons p1573946789 .nil)) (by decide +kernel)
private theorem p6295787159 : Nat.Prime 6295787159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3147893579, 1)]) (.cons p2 (.cons p3147893579 .nil)) (by decide +kernel)
private theorem p30971 : Nat.Prime 30971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1858261 : Nat.Prime 1858261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (30971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p30971 .nil)))) (by decide +kernel)
private theorem p6295788269 : Nat.Prime 6295788269 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (11, 2), (1858261, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1858261 .nil)))) (by decide +kernel)
private theorem row19835 : Covered 19835 19836 :=
  one (certified_pair (j:=19835) (d:=555) p6295787159 p6295788269 (by decide +kernel))
private theorem p2342419 : Nat.Prime 2342419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p509 .nil))))) (by decide +kernel)
private theorem p6296422273 : Nat.Prime 6296422273 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 7), (3, 1), (7, 1), (2342419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2342419 .nil)))) (by decide +kernel)
private theorem p7583 : Nat.Prime 7583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p223 .nil))) (by decide +kernel)
private theorem p138389 : Nat.Prime 138389 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (1193, 1)]) (.cons p2 (.cons p29 (.cons p1193 .nil))) (by decide +kernel)
private theorem p6296422723 : Nat.Prime 6296422723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7583, 1), (138389, 1)]) (.cons p2 (.cons p3 (.cons p7583 (.cons p138389 .nil)))) (by decide +kernel)
private theorem row19836 : Covered 19836 19837 :=
  one (certified_pair (j:=19836) (d:=225) p6296422273 p6296422723 (by decide +kernel))
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6297056867 : Nat.Prime 6297056867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (263, 1), (3457, 1), (3463, 1)]) (.cons p2 (.cons p263 (.cons p3457 (.cons p3463 .nil)))) (by decide +kernel)
private theorem p244451 : Nat.Prime 244451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (4889, 1)]) (.cons p2 (.cons p5 (.cons p4889 .nil))) (by decide +kernel)
private theorem p6297057761 : Nat.Prime 6297057761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (23, 1), (244451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p244451 .nil))))) (by decide +kernel)
private theorem row19837 : Covered 19837 19838 :=
  one (certified_pair (j:=19837) (d:=447) p6297056867 p6297057761 (by decide +kernel))
private theorem p15289 : Nat.Prime 15289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6297691991 : Nat.Prime 6297691991 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (17, 1), (2423, 1), (15289, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2423 (.cons p15289 .nil))))) (by decide +kernel)
private theorem p6297692333 : Nat.Prime 6297692333 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (41, 1), (59, 1), (71, 1), (89, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p59 (.cons p71 (.cons p89 (.cons p103 .nil)))))) (by decide +kernel)
private theorem row19838 : Covered 19838 19839 :=
  one (certified_pair (j:=19838) (d:=171) p6297691991 p6297692333 (by decide +kernel))
private theorem p1049721157 : Nat.Prime 1049721157 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 2), (11, 1), (59, 1), (179, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p179 (.cons p251 .nil)))))) (by decide +kernel)
private theorem p6298326943 : Nat.Prime 6298326943 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1049721157, 1)]) (.cons p2 (.cons p3 (.cons p1049721157 .nil))) (by decide +kernel)
private theorem p189823 : Nat.Prime 189823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p6298327141 : Nat.Prime 6298327141 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (79, 1), (189823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 (.cons p189823 .nil)))))) (by decide +kernel)
private theorem row19839 : Covered 19839 19840 :=
  one (certified_pair (j:=19839) (d:=99) p6298326943 p6298327141 (by decide +kernel))
private theorem p730399 : Nat.Prime 730399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (43, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p149 .nil))))) (by decide +kernel)
private theorem p16068779 : Nat.Prime 16068779 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (730399, 1)]) (.cons p2 (.cons p11 (.cons p730399 .nil))) (by decide +kernel)
private theorem p6298961369 : Nat.Prime 6298961369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (16068779, 1)]) (.cons p2 (.cons p7 (.cons p16068779 .nil))) (by decide +kernel)
private theorem p87881 : Nat.Prime 87881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 3)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1581859 : Nat.Prime 1581859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (87881, 1)]) (.cons p2 (.cons p3 (.cons p87881 .nil))) (by decide +kernel)
private theorem p6298962539 : Nat.Prime 6298962539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (181, 1), (1581859, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p1581859 .nil)))) (by decide +kernel)
private theorem row19840 : Covered 19840 19841 :=
  one (certified_pair (j:=19840) (d:=585) p6298961369 p6298962539 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p521317 : Nat.Prime 521317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (1609, 1)]) (.cons p2 (.cons p3 (.cons p1609 .nil))) (by decide +kernel)
private theorem p3127903 : Nat.Prime 3127903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (521317, 1)]) (.cons p2 (.cons p3 (.cons p521317 .nil))) (by decide +kernel)
private theorem p6299596643 : Nat.Prime 6299596643 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (53, 1), (3127903, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p3127903 .nil)))) (by decide +kernel)
private theorem p6299597153 : Nat.Prime 6299597153 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (29, 1), (659, 1), (10301, 1)]) (.cons p2 (.cons p29 (.cons p659 (.cons p10301 .nil)))) (by decide +kernel)
private theorem row19841 : Covered 19841 19842 :=
  one (certified_pair (j:=19841) (d:=255) p6299596643 p6299597153 (by decide +kernel))
private theorem p85313 : Nat.Prime 85313 :=
  certified_prime (a:=3) (f:=[(2, 6), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p170627 : Nat.Prime 170627 :=
  certified_prime (a:=2) (f:=[(2, 1), (85313, 1)]) (.cons p2 (.cons p85313 .nil)) (by decide +kernel)
private theorem p6300231349 : Nat.Prime 6300231349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (181, 1), (170627, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p181 (.cons p170627 .nil))))) (by decide +kernel)
private theorem p439163 : Nat.Prime 439163 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (9547, 1)]) (.cons p2 (.cons p23 (.cons p9547 .nil))) (by decide +kernel)
private theorem p6300232399 : Nat.Prime 6300232399 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (797, 1), (439163, 1)]) (.cons p2 (.cons p3 (.cons p797 (.cons p439163 .nil)))) (by decide +kernel)
private theorem row19842 : Covered 19842 19843 :=
  one (certified_pair (j:=19842) (d:=525) p6300231349 p6300232399 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p6300866783 : Nat.Prime 6300866783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 3), (1601, 1), (5737, 1)]) (.cons p2 (.cons p7 (.cons p1601 (.cons p5737 .nil)))) (by decide +kernel)
private theorem p20407 : Nat.Prime 20407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 .nil)))) (by decide +kernel)
private theorem p3795703 : Nat.Prime 3795703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (20407, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p20407 .nil)))) (by decide +kernel)
private theorem p6300866981 : Nat.Prime 6300866981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (3795703, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p3795703 .nil)))) (by decide +kernel)
private theorem row19843 : Covered 19843 19844 :=
  one (certified_pair (j:=19843) (d:=99) p6300866783 p6300866981 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6301501757 : Nat.Prime 6301501757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (1693, 1), (2917, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p1693 (.cons p2917 .nil))))) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p6301502087 : Nat.Prime 6301502087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (163, 1), (251, 1), (7001, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p251 (.cons p7001 .nil))))) (by decide +kernel)
private theorem row19844 : Covered 19844 19845 :=
  one (certified_pair (j:=19844) (d:=165) p6301501757 p6301502087 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p26932207 : Nat.Prime 26932207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (79, 1), (8117, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p8117 .nil))))) (by decide +kernel)
private theorem p6302136439 : Nat.Prime 6302136439 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (26932207, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p26932207 .nil)))) (by decide +kernel)
private theorem p78233 : Nat.Prime 78233 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p6302137549 : Nat.Prime 6302137549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (137, 1), (78233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p78233 .nil))))) (by decide +kernel)
private theorem row19845 : Covered 19845 19846 :=
  one (certified_pair (j:=19845) (d:=555) p6302136439 p6302137549 (by decide +kernel))
private theorem p74869 : Nat.Prime 74869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p367 .nil)))) (by decide +kernel)
private theorem p6302771897 : Nat.Prime 6302771897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (619, 1), (74869, 1)]) (.cons p2 (.cons p17 (.cons p619 (.cons p74869 .nil)))) (by decide +kernel)
private theorem p6302772299 : Nat.Prime 6302772299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (107, 1), (113, 1), (2687, 1)]) (.cons p2 (.cons p97 (.cons p107 (.cons p113 (.cons p2687 .nil))))) (by decide +kernel)
private theorem row19846 : Covered 19846 19847 :=
  one (certified_pair (j:=19846) (d:=201) p6302771897 p6302772299 (by decide +kernel))
private theorem p49307 : Nat.Prime 49307 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (277, 1)]) (.cons p2 (.cons p89 (.cons p277 .nil))) (by decide +kernel)
private theorem p78792587 : Nat.Prime 78792587 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (49307, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p49307 .nil)))) (by decide +kernel)
private theorem p6303406961 : Nat.Prime 6303406961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (78792587, 1)]) (.cons p2 (.cons p5 (.cons p78792587 .nil))) (by decide +kernel)
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6303407507 : Nat.Prime 6303407507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (1453, 1), (6361, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p1453 (.cons p6361 .nil))))) (by decide +kernel)
private theorem row19847 : Covered 19847 19848 :=
  one (certified_pair (j:=19847) (d:=273) p6303406961 p6303407507 (by decide +kernel))
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p558869 : Nat.Prime 558869 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (4507, 1)]) (.cons p2 (.cons p31 (.cons p4507 .nil))) (by decide +kernel)
private theorem p6304042321 : Nat.Prime 6304042321 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (47, 1), (558869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p558869 .nil))))) (by decide +kernel)
private theorem p10177 : Nat.Prime 10177 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p5902661 : Nat.Prime 5902661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (10177, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p10177 .nil)))) (by decide +kernel)
private theorem p11805323 : Nat.Prime 11805323 :=
  certified_prime (a:=2) (f:=[(2, 1), (5902661, 1)]) (.cons p2 (.cons p5902661 .nil)) (by decide +kernel)
private theorem p6304042483 : Nat.Prime 6304042483 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (11805323, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p11805323 .nil)))) (by decide +kernel)
private theorem row19848 : Covered 19848 19849 :=
  one (certified_pair (j:=19848) (d:=81) p6304042321 p6304042483 (by decide +kernel))
private theorem p48397 : Nat.Prime 48397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p109 .nil)))) (by decide +kernel)
private theorem p6304677191 : Nat.Prime 6304677191 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1861, 1), (48397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1861 (.cons p48397 .nil))))) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1576169503 : Nat.Prime 1576169503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (761, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p761 (.cons p4159 .nil))))) (by decide +kernel)
private theorem p6304678013 : Nat.Prime 6304678013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1576169503, 1)]) (.cons p2 (.cons p1576169503 .nil)) (by decide +kernel)
private theorem row19849 : Covered 19849 19850 :=
  one (certified_pair (j:=19849) (d:=411) p6304677191 p6304678013 (by decide +kernel))
private theorem p1347289 : Nat.Prime 1347289 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p769 .nil)))) (by decide +kernel)
private theorem p24251203 : Nat.Prime 24251203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1347289, 1)]) (.cons p2 (.cons p3 (.cons p1347289 .nil))) (by decide +kernel)
private theorem p242512031 : Nat.Prime 242512031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (24251203, 1)]) (.cons p2 (.cons p5 (.cons p24251203 .nil))) (by decide +kernel)
private theorem p6305312807 : Nat.Prime 6305312807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (242512031, 1)]) (.cons p2 (.cons p13 (.cons p242512031 .nil))) (by decide +kernel)
private theorem p14519 : Nat.Prime 14519 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4094359 : Nat.Prime 4094359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (47, 1), (14519, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p14519 .nil)))) (by decide +kernel)
private theorem p6305312861 : Nat.Prime 6305312861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (4094359, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p4094359 .nil))))) (by decide +kernel)
private theorem row19850 : Covered 19850 19851 :=
  one (certified_pair (j:=19850) (d:=27) p6305312807 p6305312861 (by decide +kernel))
private theorem p50893 : Nat.Prime 50893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4241, 1)]) (.cons p2 (.cons p3 (.cons p4241 .nil))) (by decide +kernel)
private theorem p6305948059 : Nat.Prime 6305948059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (193, 1), (50893, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p193 (.cons p50893 .nil))))) (by decide +kernel)
private theorem p87582613 : Nat.Prime 87582613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (509, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p509 (.cons p1103 .nil))))) (by decide +kernel)
private theorem p6305948137 : Nat.Prime 6305948137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (87582613, 1)]) (.cons p2 (.cons p3 (.cons p87582613 .nil))) (by decide +kernel)
private theorem row19851 : Covered 19851 19852 :=
  one (certified_pair (j:=19851) (d:=39) p6305948059 p6305948137 (by decide +kernel))
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p82981351 : Nat.Prime 82981351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (61, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p3023 .nil))))) (by decide +kernel)
private theorem p6306582677 : Nat.Prime 6306582677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (82981351, 1)]) (.cons p2 (.cons p19 (.cons p82981351 .nil))) (by decide +kernel)
private theorem p128969 : Nat.Prime 128969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 3), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p630658411 : Nat.Prime 630658411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (163, 1), (128969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p128969 .nil))))) (by decide +kernel)
private theorem p6306584111 : Nat.Prime 6306584111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (630658411, 1)]) (.cons p2 (.cons p5 (.cons p630658411 .nil))) (by decide +kernel)
private theorem row19852 : Covered 19852 19853 :=
  one (certified_pair (j:=19852) (d:=717) p6306582677 p6306584111 (by decide +kernel))
private theorem p27908047 : Nat.Prime 27908047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (73, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p73 (.cons p317 .nil))))) (by decide +kernel)
private theorem p6307218623 : Nat.Prime 6307218623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (113, 1), (27908047, 1)]) (.cons p2 (.cons p113 (.cons p27908047 .nil))) (by decide +kernel)
private theorem p46589 : Nat.Prime 46589 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (613, 1)]) (.cons p2 (.cons p19 (.cons p613 .nil))) (by decide +kernel)
private theorem p6307218821 : Nat.Prime 6307218821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (967, 1), (46589, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p967 (.cons p46589 .nil))))) (by decide +kernel)
private theorem row19853 : Covered 19853 19854 :=
  one (certified_pair (j:=19853) (d:=99) p6307218623 p6307218821 (by decide +kernel))
private theorem p36929 : Nat.Prime 36929 :=
  certified_prime (a:=3) (f:=[(2, 6), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p73859 : Nat.Prime 73859 :=
  certified_prime (a:=2) (f:=[(2, 1), (36929, 1)]) (.cons p2 (.cons p36929 .nil)) (by decide +kernel)
private theorem p6307854037 : Nat.Prime 6307854037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (647, 1), (73859, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p647 (.cons p73859 .nil))))) (by decide +kernel)
private theorem p18097 : Nat.Prime 18097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p6307854127 : Nat.Prime 6307854127 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (193, 1), (18097, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p193 (.cons p18097 .nil)))))) (by decide +kernel)
private theorem row19854 : Covered 19854 19855 :=
  one (certified_pair (j:=19854) (d:=45) p6307854037 p6307854127 (by decide +kernel))
private theorem p8933 : Nat.Prime 8933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1339951 : Nat.Prime 1339951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (8933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8933 .nil)))) (by decide +kernel)
private theorem p6308489309 : Nat.Prime 6308489309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (107, 1), (1339951, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p1339951 .nil)))) (by decide +kernel)
private theorem p27211 : Nat.Prime 27211 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p907 .nil)))) (by decide +kernel)
private theorem p26068139 : Nat.Prime 26068139 :=
  certified_prime (a:=2) (f:=[(2, 1), (479, 1), (27211, 1)]) (.cons p2 (.cons p479 (.cons p27211 .nil))) (by decide +kernel)
private theorem p6308489639 : Nat.Prime 6308489639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 2), (26068139, 1)]) (.cons p2 (.cons p11 (.cons p26068139 .nil))) (by decide +kernel)
private theorem row19855 : Covered 19855 19856 :=
  one (certified_pair (j:=19855) (d:=165) p6308489309 p6308489639 (by decide +kernel))
private theorem p87626731 : Nat.Prime 87626731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (89, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p89 (.cons p887 .nil)))))) (by decide +kernel)
private theorem p1577281159 : Nat.Prime 1577281159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (87626731, 1)]) (.cons p2 (.cons p3 (.cons p87626731 .nil))) (by decide +kernel)
private theorem p6309124637 : Nat.Prime 6309124637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1577281159, 1)]) (.cons p2 (.cons p1577281159 .nil)) (by decide +kernel)
private theorem p3988069 : Nat.Prime 3988069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (197, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p241 .nil))))) (by decide +kernel)
private theorem p6309125159 : Nat.Prime 6309125159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (113, 1), (3988069, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p3988069 .nil)))) (by decide +kernel)
private theorem row19856 : Covered 19856 19857 :=
  one (certified_pair (j:=19856) (d:=261) p6309124637 p6309125159 (by decide +kernel))
private theorem p91781 : Nat.Prime 91781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (353, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p353 .nil)))) (by decide +kernel)
private theorem p6309760189 : Nat.Prime 6309760189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (337, 1), (91781, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p337 (.cons p91781 .nil))))) (by decide +kernel)
private theorem p949979 : Nat.Prime 949979 :=
  certified_prime (a:=2) (f:=[(2, 1), (349, 1), (1361, 1)]) (.cons p2 (.cons p349 (.cons p1361 .nil))) (by decide +kernel)
private theorem p6309760519 : Nat.Prime 6309760519 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (41, 1), (949979, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p949979 .nil)))) (by decide +kernel)
private theorem row19857 : Covered 19857 19858 :=
  one (certified_pair (j:=19857) (d:=165) p6309760189 p6309760519 (by decide +kernel))
private theorem p6310395593 : Nat.Prime 6310395593 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (29, 1), (47, 1), (557, 1), (1039, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p557 (.cons p1039 .nil))))) (by decide +kernel)
private theorem p6310396091 : Nat.Prime 6310396091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (383, 1), (5101, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p383 (.cons p5101 .nil)))))) (by decide +kernel)
private theorem row19858 : Covered 19858 19859 :=
  one (certified_pair (j:=19858) (d:=249) p6310395593 p6310396091 (by decide +kernel))
private theorem p112939 : Nat.Prime 112939 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2689 .nil)))) (by decide +kernel)
private theorem p3155515661 : Nat.Prime 3155515661 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (127, 1), (112939, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p127 (.cons p112939 .nil))))) (by decide +kernel)
private theorem p6311031323 : Nat.Prime 6311031323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3155515661, 1)]) (.cons p2 (.cons p3155515661 .nil)) (by decide +kernel)
private theorem p73727 : Nat.Prime 73727 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1), (193, 1)]) (.cons p2 (.cons p191 (.cons p193 .nil))) (by decide +kernel)
private theorem p31555157 : Nat.Prime 31555157 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (73727, 1)]) (.cons p2 (.cons p107 (.cons p73727 .nil))) (by decide +kernel)
private theorem p6311031401 : Nat.Prime 6311031401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (31555157, 1)]) (.cons p2 (.cons p5 (.cons p31555157 .nil))) (by decide +kernel)
private theorem row19859 : Covered 19859 19860 :=
  one (certified_pair (j:=19859) (d:=39) p6311031323 p6311031401 (by decide +kernel))
private theorem p533711 : Nat.Prime 533711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (53, 2)]) (.cons p2 (.cons p5 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6311666287 : Nat.Prime 6311666287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 4), (73, 1), (533711, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p533711 .nil)))) (by decide +kernel)
private theorem p571709 : Nat.Prime 571709 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (3041, 1)]) (.cons p2 (.cons p47 (.cons p3041 .nil))) (by decide +kernel)
private theorem p52597229 : Nat.Prime 52597229 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (571709, 1)]) (.cons p2 (.cons p23 (.cons p571709 .nil))) (by decide +kernel)
private theorem p105194459 : Nat.Prime 105194459 :=
  certified_prime (a:=2) (f:=[(2, 1), (52597229, 1)]) (.cons p2 (.cons p52597229 .nil)) (by decide +kernel)
private theorem p6311667541 : Nat.Prime 6311667541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (105194459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p105194459 .nil)))) (by decide +kernel)
private theorem row19860 : Covered 19860 19861 :=
  one (certified_pair (j:=19860) (d:=627) p6311666287 p6311667541 (by decide +kernel))
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p6312302327 : Nat.Prime 6312302327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (61, 1), (547, 1), (8599, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p547 (.cons p8599 .nil))))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p73673 : Nat.Prime 73673 :=
  certified_prime (a:=3) (f:=[(2, 3), (9209, 1)]) (.cons p2 (.cons p9209 .nil)) (by decide +kernel)
private theorem p225439381 : Nat.Prime 225439381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (73673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p73673 .nil))))) (by decide +kernel)
private theorem p6312302669 : Nat.Prime 6312302669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (225439381, 1)]) (.cons p2 (.cons p7 (.cons p225439381 .nil))) (by decide +kernel)
private theorem row19861 : Covered 19861 19862 :=
  one (certified_pair (j:=19861) (d:=171) p6312302327 p6312302669 (by decide +kernel))
private theorem p114973 : Nat.Prime 114973 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p67 .nil))))) (by decide +kernel)
private theorem p3156468743 : Nat.Prime 3156468743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (53, 1), (114973, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p53 (.cons p114973 .nil))))) (by decide +kernel)
private theorem p6312937487 : Nat.Prime 6312937487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3156468743, 1)]) (.cons p2 (.cons p3156468743 .nil)) (by decide +kernel)
private theorem p3586897 : Nat.Prime 3586897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (19, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p315646937 : Nat.Prime 315646937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3586897, 1)]) (.cons p2 (.cons p11 (.cons p3586897 .nil))) (by decide +kernel)
private theorem p6312938741 : Nat.Prime 6312938741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (315646937, 1)]) (.cons p2 (.cons p5 (.cons p315646937 .nil))) (by decide +kernel)
private theorem row19862 : Covered 19862 19863 :=
  one (certified_pair (j:=19862) (d:=627) p6312937487 p6312938741 (by decide +kernel))
private theorem p623009 : Nat.Prime 623009 :=
  certified_prime (a:=3) (f:=[(2, 5), (19469, 1)]) (.cons p2 (.cons p19469 .nil)) (by decide +kernel)
private theorem p6313573207 : Nat.Prime 6313573207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (563, 1), (623009, 1)]) (.cons p2 (.cons p3 (.cons p563 (.cons p623009 .nil)))) (by decide +kernel)
private theorem p7867 : Nat.Prime 7867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p267479 : Nat.Prime 267479 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (7867, 1)]) (.cons p2 (.cons p17 (.cons p7867 .nil))) (by decide +kernel)
private theorem p6313574317 : Nat.Prime 6313574317 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (281, 1), (267479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 (.cons p267479 .nil))))) (by decide +kernel)
private theorem row19863 : Covered 19863 19864 :=
  one (certified_pair (j:=19863) (d:=555) p6313573207 p6313574317 (by decide +kernel))
private theorem p6314209091 : Nat.Prime 6314209091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (23, 1), (577, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p577 (.cons p971 .nil)))))) (by decide +kernel)
private theorem p101921 : Nat.Prime 101921 :=
  certified_prime (a:=11) (f:=[(2, 5), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6314209793 : Nat.Prime 6314209793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (11, 2), (101921, 1)]) (.cons p2 (.cons p11 (.cons p101921 .nil))) (by decide +kernel)
private theorem row19864 : Covered 19864 19865 :=
  one (certified_pair (j:=19864) (d:=351) p6314209091 p6314209793 (by decide +kernel))
private theorem p21911 : Nat.Prime 21911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p920263 : Nat.Prime 920263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (21911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21911 .nil)))) (by decide +kernel)
private theorem p6314844707 : Nat.Prime 6314844707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (73, 1), (920263, 1)]) (.cons p2 (.cons p47 (.cons p73 (.cons p920263 .nil)))) (by decide +kernel)
private theorem p161093 : Nat.Prime 161093 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p6314845601 : Nat.Prime 6314845601 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 5), (5, 2), (7, 2), (161093, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p161093 .nil)))) (by decide +kernel)
private theorem row19865 : Covered 19865 19866 :=
  one (certified_pair (j:=19865) (d:=447) p6314844707 p6314845601 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p37592147 : Nat.Prime 37592147 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (401, 1), (2467, 1)]) (.cons p2 (.cons p19 (.cons p401 (.cons p2467 .nil)))) (by decide +kernel)
private theorem p526290059 : Nat.Prime 526290059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (37592147, 1)]) (.cons p2 (.cons p7 (.cons p37592147 .nil))) (by decide +kernel)
private theorem p6315480709 : Nat.Prime 6315480709 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (526290059, 1)]) (.cons p2 (.cons p3 (.cons p526290059 .nil))) (by decide +kernel)
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6315481087 : Nat.Prime 6315481087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (47, 1), (191, 1), (3169, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 (.cons p191 (.cons p3169 .nil)))))) (by decide +kernel)
private theorem row19866 : Covered 19866 19867 :=
  one (certified_pair (j:=19866) (d:=189) p6315480709 p6315481087 (by decide +kernel))
private theorem p6316116077 : Nat.Prime 6316116077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (139, 1), (307, 1), (37003, 1)]) (.cons p2 (.cons p139 (.cons p307 (.cons p37003 .nil)))) (by decide +kernel)
private theorem p340859 : Nat.Prime 340859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p251 .nil)))) (by decide +kernel)
private theorem p6316117271 : Nat.Prime 6316117271 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (109, 1), (340859, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p109 (.cons p340859 .nil))))) (by decide +kernel)
private theorem row19867 : Covered 19867 19868 :=
  one (certified_pair (j:=19867) (d:=597) p6316116077 p6316117271 (by decide +kernel))
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p36299 : Nat.Prime 36299 :=
  certified_prime (a:=2) (f:=[(2, 1), (18149, 1)]) (.cons p2 (.cons p18149 .nil)) (by decide +kernel)
private theorem p6316751981 : Nat.Prime 6316751981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (113, 1), (36299, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p113 (.cons p36299 .nil)))))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1002341 : Nat.Prime 1002341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p6316752983 : Nat.Prime 6316752983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (137, 1), (1002341, 1)]) (.cons p2 (.cons p23 (.cons p137 (.cons p1002341 .nil)))) (by decide +kernel)
private theorem row19868 : Covered 19868 19869 :=
  one (certified_pair (j:=19868) (d:=501) p6316751981 p6316752983 (by decide +kernel))
private theorem p6317388031 : Nat.Prime 6317388031 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (191, 1), (379, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p379 (.cons p2909 .nil)))))) (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p2166457 : Nat.Prime 2166457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (4751, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4751 .nil)))) (by decide +kernel)
private theorem p6317388613 : Nat.Prime 6317388613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 6), (2166457, 1)]) (.cons p2 (.cons p3 (.cons p2166457 .nil))) (by decide +kernel)
private theorem row19869 : Covered 19869 19870 :=
  one (certified_pair (j:=19869) (d:=291) p6317388031 p6317388613 (by decide +kernel))
private theorem p51341 : Nat.Prime 51341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p151 .nil)))) (by decide +kernel)
private theorem p10781611 : Nat.Prime 10781611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (51341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p51341 .nil))))) (by decide +kernel)
private theorem p6318024047 : Nat.Prime 6318024047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (293, 1), (10781611, 1)]) (.cons p2 (.cons p293 (.cons p10781611 .nil))) (by decide +kernel)
private theorem p136813 : Nat.Prime 136813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p877 .nil)))) (by decide +kernel)
private theorem p6318024341 : Nat.Prime 6318024341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (2309, 1), (136813, 1)]) (.cons p2 (.cons p5 (.cons p2309 (.cons p136813 .nil)))) (by decide +kernel)
private theorem row19870 : Covered 19870 19871 :=
  one (certified_pair (j:=19870) (d:=147) p6318024047 p6318024341 (by decide +kernel))
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p851801 : Nat.Prime 851801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (4259, 1)]) (.cons p2 (.cons p5 (.cons p4259 .nil))) (by decide +kernel)
private theorem p6318659819 : Nat.Prime 6318659819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3709, 1), (851801, 1)]) (.cons p2 (.cons p3709 (.cons p851801 .nil))) (by decide +kernel)
private theorem p105649 : Nat.Prime 105649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1267789 : Nat.Prime 1267789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (105649, 1)]) (.cons p2 (.cons p3 (.cons p105649 .nil))) (by decide +kernel)
private theorem p6318660377 : Nat.Prime 6318660377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (89, 1), (1267789, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p1267789 .nil)))) (by decide +kernel)
private theorem row19871 : Covered 19871 19872 :=
  one (certified_pair (j:=19871) (d:=279) p6318659819 p6318660377 (by decide +kernel))
private theorem p37489 : Nat.Prime 37489 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (11, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p6319295797 : Nat.Prime 6319295797 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (1277, 1), (37489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1277 (.cons p37489 .nil))))) (by decide +kernel)
private theorem p28097 : Nat.Prime 28097 :=
  certified_prime (a:=3) (f:=[(2, 6), (439, 1)]) (.cons p2 (.cons p439 .nil)) (by decide +kernel)
private theorem p6319296271 : Nat.Prime 6319296271 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 2), (17, 1), (28097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p28097 .nil)))))) (by decide +kernel)
private theorem row19872 : Covered 19872 19873 :=
  one (certified_pair (j:=19872) (d:=237) p6319295797 p6319296271 (by decide +kernel))
private theorem p3009491 : Nat.Prime 3009491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (109, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 (.cons p251 .nil))))) (by decide +kernel)
private theorem p90284731 : Nat.Prime 90284731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (3009491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3009491 .nil)))) (by decide +kernel)
private theorem p6319931171 : Nat.Prime 6319931171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (90284731, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p90284731 .nil)))) (by decide +kernel)
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p4202083 : Nat.Prime 4202083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (4967, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p4967 .nil)))) (by decide +kernel)
private theorem p6319932833 : Nat.Prime 6319932833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (47, 1), (4202083, 1)]) (.cons p2 (.cons p47 (.cons p4202083 .nil))) (by decide +kernel)
private theorem row19873 : Covered 19873 19874 :=
  one (certified_pair (j:=19873) (d:=831) p6319931171 p6319932833 (by decide +kernel))
private theorem p38149 : Nat.Prime 38149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p152597 : Nat.Prime 152597 :=
  certified_prime (a:=2) (f:=[(2, 2), (38149, 1)]) (.cons p2 (.cons p38149 .nil)) (by decide +kernel)
private theorem p6320567741 : Nat.Prime 6320567741 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (19, 1), (109, 1), (152597, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p109 (.cons p152597 .nil))))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p17891 : Nat.Prime 17891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1789, 1)]) (.cons p2 (.cons p5 (.cons p1789 .nil))) (by decide +kernel)
private theorem p176641 : Nat.Prime 176641 :=
  certified_prime (a:=14) (f:=[(2, 9), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6320568263 : Nat.Prime 6320568263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17891, 1), (176641, 1)]) (.cons p2 (.cons p17891 (.cons p176641 .nil))) (by decide +kernel)
private theorem row19874 : Covered 19874 19875 :=
  one (certified_pair (j:=19874) (d:=261) p6320567741 p6320568263 (by decide +kernel))
private theorem p6321203767 : Nat.Prime 6321203767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (127, 1), (877, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p877 (.cons p1051 .nil))))) (by decide +kernel)
private theorem p6321204301 : Nat.Prime 6321204301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (61, 1), (109, 1), (3169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p109 (.cons p3169 .nil)))))) (by decide +kernel)
private theorem row19875 : Covered 19875 19876 :=
  one (certified_pair (j:=19875) (d:=267) p6321203767 p6321204301 (by decide +kernel))
private theorem p5471 : Nat.Prime 5471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p6321838979 : Nat.Prime 6321838979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (907, 1), (5471, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p907 (.cons p5471 .nil))))) (by decide +kernel)
private theorem p95071 : Nat.Prime 95071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3169 .nil)))) (by decide +kernel)
private theorem p6321841217 : Nat.Prime 6321841217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (1039, 1), (95071, 1)]) (.cons p2 (.cons p1039 (.cons p95071 .nil))) (by decide +kernel)
private theorem row19876 : Covered 19876 19877 :=
  one (certified_pair (j:=19876) (d:=1119) p6321838979 p6321841217 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p6322475921 : Nat.Prime 6322475921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (107, 1), (677, 1), (1091, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p677 (.cons p1091 .nil))))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p414643 : Nat.Prime 414643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p3161238233 : Nat.Prime 3161238233 :=
  certified_prime (a:=3) (f:=[(2, 3), (953, 1), (414643, 1)]) (.cons p2 (.cons p953 (.cons p414643 .nil))) (by decide +kernel)
private theorem p6322476467 : Nat.Prime 6322476467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3161238233, 1)]) (.cons p2 (.cons p3161238233 .nil)) (by decide +kernel)
private theorem row19877 : Covered 19877 19878 :=
  one (certified_pair (j:=19877) (d:=273) p6322475921 p6322476467 (by decide +kernel))
private theorem p18379 : Nat.Prime 18379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p17276261 : Nat.Prime 17276261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (18379, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p18379 .nil)))) (by decide +kernel)
private theorem p6323111527 : Nat.Prime 6323111527 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (17276261, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p17276261 .nil)))) (by decide +kernel)
private theorem p42181 : Nat.Prime 42181 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p506173 : Nat.Prime 506173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (42181, 1)]) (.cons p2 (.cons p3 (.cons p42181 .nil))) (by decide +kernel)
private theorem p6323113117 : Nat.Prime 6323113117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (347, 1), (506173, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p506173 .nil)))) (by decide +kernel)
private theorem row19878 : Covered 19878 19879 :=
  one (certified_pair (j:=19878) (d:=795) p6323111527 p6323113117 (by decide +kernel))
private theorem p6323748161 : Nat.Prime 6323748161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (41, 1), (97, 1), (4969, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p97 (.cons p4969 .nil))))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p15017 : Nat.Prime 15017 :=
  certified_prime (a:=3) (f:=[(2, 3), (1877, 1)]) (.cons p2 (.cons p1877 .nil)) (by decide +kernel)
private theorem p6323748803 : Nat.Prime 6323748803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (4297, 1), (15017, 1)]) (.cons p2 (.cons p7 (.cons p4297 (.cons p15017 .nil)))) (by decide +kernel)
private theorem row19879 : Covered 19879 19880 :=
  one (certified_pair (j:=19879) (d:=321) p6323748161 p6323748803 (by decide +kernel))
private theorem p19763701 : Nat.Prime 19763701 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (53, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p790548041 : Nat.Prime 790548041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19763701, 1)]) (.cons p2 (.cons p5 (.cons p19763701 .nil))) (by decide +kernel)
private theorem p6324384329 : Nat.Prime 6324384329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (790548041, 1)]) (.cons p2 (.cons p790548041 .nil)) (by decide +kernel)
private theorem p9311 : Nat.Prime 9311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6324385019 : Nat.Prime 6324385019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (29, 1), (239, 1), (9311, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p239 (.cons p9311 .nil))))) (by decide +kernel)
private theorem row19880 : Covered 19880 19881 :=
  one (certified_pair (j:=19880) (d:=345) p6324384329 p6324385019 (by decide +kernel))
private theorem p14197 : Nat.Prime 14197 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6325019047 : Nat.Prime 6325019047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (467, 1), (14197, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p467 (.cons p14197 .nil))))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p21401 : Nat.Prime 21401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p6325022749 : Nat.Prime 6325022749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2239, 1), (21401, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2239 (.cons p21401 .nil))))) (by decide +kernel)
private theorem row19881 : Covered 19881 19882 :=
  one (certified_pair (j:=19881) (d:=1851) p6325019047 p6325022749 (by decide +kernel))
private theorem p14376493 : Nat.Prime 14376493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (17, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p139 .nil))))) (by decide +kernel)
private theorem p316282847 : Nat.Prime 316282847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (14376493, 1)]) (.cons p2 (.cons p11 (.cons p14376493 .nil))) (by decide +kernel)
private theorem p6325656941 : Nat.Prime 6325656941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (316282847, 1)]) (.cons p2 (.cons p5 (.cons p316282847 .nil))) (by decide +kernel)
private theorem p11020309 : Nat.Prime 11020309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p1723 .nil))))) (by decide +kernel)
private theorem p6325657367 : Nat.Prime 6325657367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (41, 1), (11020309, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p11020309 .nil)))) (by decide +kernel)
private theorem row19882 : Covered 19882 19883 :=
  one (certified_pair (j:=19882) (d:=213) p6325656941 p6325657367 (by decide +kernel))
private theorem p14891 : Nat.Prime 14891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1489, 1)]) (.cons p2 (.cons p5 (.cons p1489 .nil))) (by decide +kernel)
private theorem p16648139 : Nat.Prime 16648139 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (43, 1), (14891, 1)]) (.cons p2 (.cons p13 (.cons p43 (.cons p14891 .nil)))) (by decide +kernel)
private theorem p6326292821 : Nat.Prime 6326292821 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (16648139, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p16648139 .nil)))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6326294063 : Nat.Prime 6326294063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (31, 1), (281, 1), (3001, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p281 (.cons p3001 .nil))))) (by decide +kernel)
private theorem row19883 : Covered 19883 19884 :=
  one (certified_pair (j:=19883) (d:=621) p6326292821 p6326294063 (by decide +kernel))
private theorem p2945497 : Nat.Prime 2945497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p107 .nil))))) (by decide +kernel)
private theorem p6326927557 : Nat.Prime 6326927557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (179, 1), (2945497, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p2945497 .nil)))) (by decide +kernel)
private theorem p392149 : Nat.Prime 392149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p6326931967 : Nat.Prime 6326931967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (2689, 1), (392149, 1)]) (.cons p2 (.cons p3 (.cons p2689 (.cons p392149 .nil)))) (by decide +kernel)
private theorem row19884 : Covered 19884 19885 :=
  one (certified_pair (j:=19884) (d:=2205) p6326927557 p6326931967 (by decide +kernel))
private theorem p5531089 : Nat.Prime 5531089 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (139, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p829 .nil)))) (by decide +kernel)
private theorem p6327565817 : Nat.Prime 6327565817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (11, 1), (13, 1), (5531089, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p5531089 .nil)))) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p57523331 : Nat.Prime 57523331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (941, 1), (6113, 1)]) (.cons p2 (.cons p5 (.cons p941 (.cons p6113 .nil)))) (by decide +kernel)
private theorem p6327566411 : Nat.Prime 6327566411 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (57523331, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p57523331 .nil)))) (by decide +kernel)
private theorem row19885 : Covered 19885 19886 :=
  one (certified_pair (j:=19885) (d:=297) p6327565817 p6327566411 (by decide +kernel))
private theorem p45179 : Nat.Prime 45179 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (461, 1)]) (.cons p2 (.cons p7 (.cons p461 .nil))) (by decide +kernel)
private theorem p90359 : Nat.Prime 90359 :=
  certified_prime (a:=11) (f:=[(2, 1), (45179, 1)]) (.cons p2 (.cons p45179 .nil)) (by decide +kernel)
private theorem p6328202207 : Nat.Prime 6328202207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 2), (97, 1), (90359, 1)]) (.cons p2 (.cons p19 (.cons p97 (.cons p90359 .nil)))) (by decide +kernel)
private theorem p16309801 : Nat.Prime 16309801 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 2), (13, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p6328202789 : Nat.Prime 6328202789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (16309801, 1)]) (.cons p2 (.cons p97 (.cons p16309801 .nil))) (by decide +kernel)
private theorem row19886 : Covered 19886 19887 :=
  one (certified_pair (j:=19886) (d:=291) p6328202207 p6328202789 (by decide +kernel))
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p1054806461 : Nat.Prime 1054806461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (181, 1), (4349, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p181 (.cons p4349 .nil))))) (by decide +kernel)
private theorem p6328838767 : Nat.Prime 6328838767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1054806461, 1)]) (.cons p2 (.cons p3 (.cons p1054806461 .nil))) (by decide +kernel)
private theorem p6328839061 : Nat.Prime 6328839061 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (61, 1), (569, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p569 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem row19887 : Covered 19887 19888 :=
  one (certified_pair (j:=19887) (d:=147) p6328838767 p6328839061 (by decide +kernel))
private theorem p6329475161 : Nat.Prime 6329475161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (59, 1), (467, 1), (5743, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p467 (.cons p5743 .nil))))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p109128889 : Nat.Prime 109128889 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 2), (11, 1), (227, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 (.cons p607 .nil))))) (by decide +kernel)
private theorem p6329475563 : Nat.Prime 6329475563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (109128889, 1)]) (.cons p2 (.cons p29 (.cons p109128889 .nil))) (by decide +kernel)
private theorem row19888 : Covered 19888 19889 :=
  one (certified_pair (j:=19888) (d:=201) p6329475161 p6329475563 (by decide +kernel))
private theorem p264283 : Nat.Prime 264283 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (17, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2591 .nil)))) (by decide +kernel)
private theorem p1585699 : Nat.Prime 1585699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (264283, 1)]) (.cons p2 (.cons p3 (.cons p264283 .nil))) (by decide +kernel)
private theorem p6342797 : Nat.Prime 6342797 :=
  certified_prime (a:=2) (f:=[(2, 2), (1585699, 1)]) (.cons p2 (.cons p1585699 .nil)) (by decide +kernel)
private theorem p6330111407 : Nat.Prime 6330111407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (499, 1), (6342797, 1)]) (.cons p2 (.cons p499 (.cons p6342797 .nil))) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p460171 : Nat.Prime 460171 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (5113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5113 .nil)))) (by decide +kernel)
private theorem p6330112277 : Nat.Prime 6330112277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (181, 1), (460171, 1)]) (.cons p2 (.cons p19 (.cons p181 (.cons p460171 .nil)))) (by decide +kernel)
private theorem row19889 : Covered 19889 19890 :=
  one (certified_pair (j:=19889) (d:=435) p6330111407 p6330112277 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p3067223 : Nat.Prime 3067223 :=
  certified_prime (a:=5) (f:=[(2, 1), (397, 1), (3863, 1)]) (.cons p2 (.cons p397 (.cons p3863 .nil))) (by decide +kernel)
private theorem p1055124713 : Nat.Prime 1055124713 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (3067223, 1)]) (.cons p2 (.cons p43 (.cons p3067223 .nil))) (by decide +kernel)
private theorem p6330748279 : Nat.Prime 6330748279 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1055124713, 1)]) (.cons p2 (.cons p3 (.cons p1055124713 .nil))) (by decide +kernel)
private theorem p19539347 : Nat.Prime 19539347 :=
  certified_prime (a:=2) (f:=[(2, 1), (251, 1), (38923, 1)]) (.cons p2 (.cons p251 (.cons p38923 .nil))) (by decide +kernel)
private theorem p6330748429 : Nat.Prime 6330748429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (19539347, 1)]) (.cons p2 (.cons p3 (.cons p19539347 .nil))) (by decide +kernel)
private theorem row19890 : Covered 19890 19891 :=
  one (certified_pair (j:=19890) (d:=75) p6330748279 p6330748429 (by decide +kernel))
private theorem p6331384277 : Nat.Prime 6331384277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (4931, 1), (6551, 1)]) (.cons p2 (.cons p7 (.cons p4931 (.cons p6551 .nil)))) (by decide +kernel)
private theorem p15467 : Nat.Prime 15467 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p102337 : Nat.Prime 102337 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3165692759 : Nat.Prime 3165692759 :=
  certified_prime (a:=11) (f:=[(2, 1), (15467, 1), (102337, 1)]) (.cons p2 (.cons p15467 (.cons p102337 .nil))) (by decide +kernel)
private theorem p6331385519 : Nat.Prime 6331385519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3165692759, 1)]) (.cons p2 (.cons p3165692759 .nil)) (by decide +kernel)
private theorem row19891 : Covered 19891 19892 :=
  one (certified_pair (j:=19891) (d:=621) p6331384277 p6331385519 (by decide +kernel))
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p69491 : Nat.Prime 69491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6949, 1)]) (.cons p2 (.cons p5 (.cons p6949 .nil))) (by decide +kernel)
private theorem p4725389 : Nat.Prime 4725389 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (69491, 1)]) (.cons p2 (.cons p17 (.cons p69491 .nil))) (by decide +kernel)
private theorem p6332021261 : Nat.Prime 6332021261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (4725389, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p4725389 .nil)))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p16575973 : Nat.Prime 16575973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p4813 .nil))))) (by decide +kernel)
private theorem p6332021687 : Nat.Prime 6332021687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (191, 1), (16575973, 1)]) (.cons p2 (.cons p191 (.cons p16575973 .nil))) (by decide +kernel)
private theorem row19892 : Covered 19892 19893 :=
  one (certified_pair (j:=19892) (d:=213) p6332021261 p6332021687 (by decide +kernel))
private theorem p61463 : Nat.Prime 61463 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (389, 1)]) (.cons p2 (.cons p79 (.cons p389 .nil))) (by decide +kernel)
private theorem p3319003 : Nat.Prime 3319003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (61463, 1)]) (.cons p2 (.cons p3 (.cons p61463 .nil))) (by decide +kernel)
private theorem p19914019 : Nat.Prime 19914019 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (3319003, 1)]) (.cons p2 (.cons p3 (.cons p3319003 .nil))) (by decide +kernel)
private theorem p6332658043 : Nat.Prime 6332658043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (19914019, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p19914019 .nil)))) (by decide +kernel)
private theorem p65393 : Nat.Prime 65393 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (67, 1)]) (.cons p2 (.cons p61 (.cons p67 .nil))) (by decide +kernel)
private theorem p6332658121 : Nat.Prime 6332658121 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 3), (3, 2), (5, 1), (269, 1), (65393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p65393 .nil))))) (by decide +kernel)
private theorem row19893 : Covered 19893 19894 :=
  one (certified_pair (j:=19893) (d:=39) p6332658043 p6332658121 (by decide +kernel))
private theorem p775189 : Nat.Prime 775189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (61, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p353 .nil)))) (by decide +kernel)
private theorem p6333294131 : Nat.Prime 6333294131 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (19, 1), (43, 1), (775189, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p775189 .nil))))) (by decide +kernel)
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p6333295313 : Nat.Prime 6333295313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (103, 1), (373, 1), (10303, 1)]) (.cons p2 (.cons p103 (.cons p373 (.cons p10303 .nil)))) (by decide +kernel)
private theorem row19894 : Covered 19894 19895 :=
  one (certified_pair (j:=19894) (d:=591) p6333294131 p6333295313 (by decide +kernel))
private theorem p22961 : Nat.Prime 22961 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3857449 : Nat.Prime 3857449 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (22961, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22961 .nil)))) (by decide +kernel)
private theorem p6333931259 : Nat.Prime 6333931259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (821, 1), (3857449, 1)]) (.cons p2 (.cons p821 (.cons p3857449 .nil))) (by decide +kernel)
private theorem p64849 : Nat.Prime 64849 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 .nil)))) (by decide +kernel)
private theorem p6333931529 : Nat.Prime 6333931529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (421, 1), (64849, 1)]) (.cons p2 (.cons p29 (.cons p421 (.cons p64849 .nil)))) (by decide +kernel)
private theorem row19895 : Covered 19895 19896 :=
  one (certified_pair (j:=19895) (d:=135) p6333931259 p6333931529 (by decide +kernel))
private theorem p60343 : Nat.Prime 60343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p113 .nil)))) (by decide +kernel)
private theorem p29326699 : Nat.Prime 29326699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (60343, 1)]) (.cons p2 (.cons p3 (.cons p60343 .nil))) (by decide +kernel)
private theorem p351920389 : Nat.Prime 351920389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29326699, 1)]) (.cons p2 (.cons p3 (.cons p29326699 .nil))) (by decide +kernel)
private theorem p6334567003 : Nat.Prime 6334567003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (351920389, 1)]) (.cons p2 (.cons p3 (.cons p351920389 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p16487 : Nat.Prime 16487 :=
  certified_prime (a:=5) (f:=[(2, 1), (8243, 1)]) (.cons p2 (.cons p8243 .nil)) (by decide +kernel)
private theorem p6334569193 : Nat.Prime 6334569193 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (2287, 1), (16487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2287 (.cons p16487 .nil))))) (by decide +kernel)
private theorem row19896 : Covered 19896 19897 :=
  one (certified_pair (j:=19896) (d:=1095) p6334567003 p6334569193 (by decide +kernel))
private theorem p41678977 : Nat.Prime 41678977 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (311, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p349 .nil)))) (by decide +kernel)
private theorem p3167602253 : Nat.Prime 3167602253 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (41678977, 1)]) (.cons p2 (.cons p19 (.cons p41678977 .nil))) (by decide +kernel)
private theorem p6335204507 : Nat.Prime 6335204507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3167602253, 1)]) (.cons p2 (.cons p3167602253 .nil)) (by decide +kernel)
private theorem p158380129 : Nat.Prime 158380129 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1), (89, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p89 (.cons p167 .nil))))) (by decide +kernel)
private theorem p6335205161 : Nat.Prime 6335205161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (158380129, 1)]) (.cons p2 (.cons p5 (.cons p158380129 .nil))) (by decide +kernel)
private theorem row19897 : Covered 19897 19898 :=
  one (certified_pair (j:=19897) (d:=327) p6335204507 p6335205161 (by decide +kernel))
private theorem p6335841521 : Nat.Prime 6335841521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (37, 2), (41, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p41 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p32051 : Nat.Prime 32051 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p3167920841 : Nat.Prime 3167920841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (353, 1), (32051, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p353 (.cons p32051 .nil))))) (by decide +kernel)
private theorem p6335841683 : Nat.Prime 6335841683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3167920841, 1)]) (.cons p2 (.cons p3167920841 .nil)) (by decide +kernel)
private theorem row19898 : Covered 19898 19899 :=
  one (certified_pair (j:=19898) (d:=81) p6335841521 p6335841683 (by decide +kernel))
private theorem p116681 : Nat.Prime 116681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2917, 1)]) (.cons p2 (.cons p5 (.cons p2917 .nil))) (by decide +kernel)
private theorem p6336478387 : Nat.Prime 6336478387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (431, 1), (116681, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p431 (.cons p116681 .nil))))) (by decide +kernel)
private theorem p6947893 : Nat.Prime 6947893 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (7, 1), (79, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p349 .nil))))) (by decide +kernel)
private theorem p6336478417 : Nat.Prime 6336478417 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (6947893, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6947893 .nil)))) (by decide +kernel)
private theorem row19899 : Covered 19899 19900 :=
  one (certified_pair (j:=19899) (d:=15) p6336478387 p6336478417 (by decide +kernel))
private theorem p65323 : Nat.Prime 65323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p191 .nil)))) (by decide +kernel)
private theorem p6337114877 : Nat.Prime 6337114877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (79, 1), (307, 1), (65323, 1)]) (.cons p2 (.cons p79 (.cons p307 (.cons p65323 .nil)))) (by decide +kernel)
private theorem p451361 : Nat.Prime 451361 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p902723 : Nat.Prime 902723 :=
  certified_prime (a:=2) (f:=[(2, 1), (451361, 1)]) (.cons p2 (.cons p451361 .nil)) (by decide +kernel)
private theorem p48747043 : Nat.Prime 48747043 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (902723, 1)]) (.cons p2 (.cons p3 (.cons p902723 .nil))) (by decide +kernel)
private theorem p6337115591 : Nat.Prime 6337115591 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (48747043, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p48747043 .nil)))) (by decide +kernel)
private theorem row19900 : Covered 19900 19901 :=
  one (certified_pair (j:=19900) (d:=357) p6337114877 p6337115591 (by decide +kernel))
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p136849 : Nat.Prime 136849 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p6337750889 : Nat.Prime 6337750889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (827, 1), (136849, 1)]) (.cons p2 (.cons p7 (.cons p827 (.cons p136849 .nil)))) (by decide +kernel)
private theorem p6977 : Nat.Prime 6977 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1)]) (.cons p2 (.cons p109 .nil)) (by decide +kernel)
private theorem p26717 : Nat.Prime 26717 :=
  certified_prime (a:=2) (f:=[(2, 2), (6679, 1)]) (.cons p2 (.cons p6679 .nil)) (by decide +kernel)
private theorem p6337753307 : Nat.Prime 6337753307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (6977, 1), (26717, 1)]) (.cons p2 (.cons p17 (.cons p6977 (.cons p26717 .nil)))) (by decide +kernel)
private theorem row19901 : Covered 19901 19902 :=
  one (certified_pair (j:=19901) (d:=1209) p6337750889 p6337753307 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p2934439 : Nat.Prime 2934439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p2213 .nil))))) (by decide +kernel)
private theorem p11737757 : Nat.Prime 11737757 :=
  certified_prime (a:=2) (f:=[(2, 2), (2934439, 1)]) (.cons p2 (.cons p2934439 .nil)) (by decide +kernel)
private theorem p6338388781 : Nat.Prime 6338388781 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (11737757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11737757 .nil)))) (by decide +kernel)
private theorem p16361 : Nat.Prime 16361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p916217 : Nat.Prime 916217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (16361, 1)]) (.cons p2 (.cons p7 (.cons p16361 .nil))) (by decide +kernel)
private theorem p6338389207 : Nat.Prime 6338389207 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1153, 1), (916217, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p916217 .nil)))) (by decide +kernel)
private theorem row19902 : Covered 19902 19903 :=
  one (certified_pair (j:=19902) (d:=213) p6338388781 p6338389207 (by decide +kernel))
private theorem p399989 : Nat.Prime 399989 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (277, 1)]) (.cons p2 (.cons p19 (.cons p277 .nil))) (by decide +kernel)
private theorem p6339025673 : Nat.Prime 6339025673 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (283, 1), (399989, 1)]) (.cons p2 (.cons p7 (.cons p283 (.cons p399989 .nil)))) (by decide +kernel)
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p633902617 : Nat.Prime 633902617 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (877, 1), (10039, 1)]) (.cons p2 (.cons p3 (.cons p877 (.cons p10039 .nil)))) (by decide +kernel)
private theorem p6339026171 : Nat.Prime 6339026171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (633902617, 1)]) (.cons p2 (.cons p5 (.cons p633902617 .nil))) (by decide +kernel)
private theorem row19903 : Covered 19903 19904 :=
  one (certified_pair (j:=19903) (d:=249) p6339025673 p6339026171 (by decide +kernel))
private theorem p57331 : Nat.Prime 57331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p33366643 : Nat.Prime 33366643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (57331, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p57331 .nil)))) (by decide +kernel)
private theorem p6339662171 : Nat.Prime 6339662171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (33366643, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p33366643 .nil)))) (by decide +kernel)
private theorem p1138589 : Nat.Prime 1138589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p229 .nil)))) (by decide +kernel)
private theorem p198114487 : Nat.Prime 198114487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (1138589, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1138589 .nil)))) (by decide +kernel)
private theorem p792457949 : Nat.Prime 792457949 :=
  certified_prime (a:=2) (f:=[(2, 2), (198114487, 1)]) (.cons p2 (.cons p198114487 .nil)) (by decide +kernel)
private theorem p6339663593 : Nat.Prime 6339663593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (792457949, 1)]) (.cons p2 (.cons p792457949 .nil)) (by decide +kernel)
private theorem row19904 : Covered 19904 19905 :=
  one (certified_pair (j:=19904) (d:=711) p6339662171 p6339663593 (by decide +kernel))
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p1715449 : Nat.Prime 1715449 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (10211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10211 .nil)))) (by decide +kernel)
private theorem p150959513 : Nat.Prime 150959513 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1715449, 1)]) (.cons p2 (.cons p11 (.cons p1715449 .nil))) (by decide +kernel)
private theorem p6340299547 : Nat.Prime 6340299547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (150959513, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p150959513 .nil)))) (by decide +kernel)
private theorem p270953 : Nat.Prime 270953 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3079, 1)]) (.cons p2 (.cons p11 (.cons p3079 .nil))) (by decide +kernel)
private theorem p6340300201 : Nat.Prime 6340300201 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (13, 1), (270953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p270953 .nil))))) (by decide +kernel)
private theorem row19905 : Covered 19905 19906 :=
  one (certified_pair (j:=19905) (d:=327) p6340299547 p6340300201 (by decide +kernel))
private theorem p126233 : Nat.Prime 126233 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (509, 1)]) (.cons p2 (.cons p31 (.cons p509 .nil))) (by decide +kernel)
private theorem p137846437 : Nat.Prime 137846437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (126233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p126233 .nil))))) (by decide +kernel)
private theorem p6340936103 : Nat.Prime 6340936103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (137846437, 1)]) (.cons p2 (.cons p23 (.cons p137846437 .nil))) (by decide +kernel)
private theorem p11467 : Nat.Prime 11467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p45869 : Nat.Prime 45869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11467, 1)]) (.cons p2 (.cons p11467 .nil)) (by decide +kernel)
private theorem p917381 : Nat.Prime 917381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (45869, 1)]) (.cons p2 (.cons p5 (.cons p45869 .nil))) (by decide +kernel)
private theorem p29356193 : Nat.Prime 29356193 :=
  certified_prime (a:=3) (f:=[(2, 5), (917381, 1)]) (.cons p2 (.cons p917381 .nil)) (by decide +kernel)
private theorem p1585234423 : Nat.Prime 1585234423 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (29356193, 1)]) (.cons p2 (.cons p3 (.cons p29356193 .nil))) (by decide +kernel)
private theorem p6340937693 : Nat.Prime 6340937693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1585234423, 1)]) (.cons p2 (.cons p1585234423 .nil)) (by decide +kernel)
private theorem row19906 : Covered 19906 19907 :=
  one (certified_pair (j:=19906) (d:=795) p6340936103 p6340937693 (by decide +kernel))
private theorem p52813 : Nat.Prime 52813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p6341573789 : Nat.Prime 6341573789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (2729, 1), (52813, 1)]) (.cons p2 (.cons p11 (.cons p2729 (.cons p52813 .nil)))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p55147 : Nat.Prime 55147 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6341574119 : Nat.Prime 6341574119 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (5227, 1), (55147, 1)]) (.cons p2 (.cons p11 (.cons p5227 (.cons p55147 .nil)))) (by decide +kernel)
private theorem row19907 : Covered 19907 19908 :=
  one (certified_pair (j:=19907) (d:=165) p6341573789 p6341574119 (by decide +kernel))
private theorem p55633429 : Nat.Prime 55633429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (613, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p2521 .nil)))) (by decide +kernel)
private theorem p6342210907 : Nat.Prime 6342210907 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (55633429, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p55633429 .nil)))) (by decide +kernel)
private theorem p410339 : Nat.Prime 410339 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (1031, 1)]) (.cons p2 (.cons p199 (.cons p1031 .nil))) (by decide +kernel)
private theorem p820679 : Nat.Prime 820679 :=
  certified_prime (a:=13) (f:=[(2, 1), (410339, 1)]) (.cons p2 (.cons p410339 .nil)) (by decide +kernel)
private theorem p1641359 : Nat.Prime 1641359 :=
  certified_prime (a:=11) (f:=[(2, 1), (820679, 1)]) (.cons p2 (.cons p820679 .nil)) (by decide +kernel)
private theorem p6342211177 : Nat.Prime 6342211177 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (1641359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p1641359 .nil))))) (by decide +kernel)
private theorem row19908 : Covered 19908 19909 :=
  one (certified_pair (j:=19908) (d:=135) p6342210907 p6342211177 (by decide +kernel))
private theorem p2233397 : Nat.Prime 2233397 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (193, 1), (263, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p263 .nil)))) (by decide +kernel)
private theorem p6342847481 : Nat.Prime 6342847481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (71, 1), (2233397, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p2233397 .nil)))) (by decide +kernel)
private theorem p355501 : Nat.Prime 355501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 3), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6342848843 : Nat.Prime 6342848843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (811, 1), (355501, 1)]) (.cons p2 (.cons p11 (.cons p811 (.cons p355501 .nil)))) (by decide +kernel)
private theorem row19909 : Covered 19909 19910 :=
  one (certified_pair (j:=19909) (d:=681) p6342847481 p6342848843 (by decide +kernel))
private theorem p74231 : Nat.Prime 74231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p571 .nil)))) (by decide +kernel)
private theorem p7274639 : Nat.Prime 7274639 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (74231, 1)]) (.cons p2 (.cons p7 (.cons p74231 .nil))) (by decide +kernel)
private theorem p6343485209 : Nat.Prime 6343485209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (109, 1), (7274639, 1)]) (.cons p2 (.cons p109 (.cons p7274639 .nil))) (by decide +kernel)
private theorem p39821 : Nat.Prime 39821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p53758351 : Nat.Prime 53758351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (39821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p39821 .nil)))) (by decide +kernel)
private theorem p6343485419 : Nat.Prime 6343485419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (53758351, 1)]) (.cons p2 (.cons p59 (.cons p53758351 .nil))) (by decide +kernel)
private theorem row19910 : Covered 19910 19911 :=
  one (certified_pair (j:=19910) (d:=105) p6343485209 p6343485419 (by decide +kernel))
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p6344122459 : Nat.Prime 6344122459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (307, 1), (10663, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p307 (.cons p10663 .nil)))))) (by decide +kernel)
private theorem p2149093 : Nat.Prime 2149093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6344122537 : Nat.Prime 6344122537 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (41, 1), (2149093, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2149093 .nil)))) (by decide +kernel)
private theorem row19911 : Covered 19911 19912 :=
  one (certified_pair (j:=19911) (d:=39) p6344122459 p6344122537 (by decide +kernel))
private theorem p6344759609 : Nat.Prime 6344759609 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (11, 1), (3779, 1), (19079, 1)]) (.cons p2 (.cons p11 (.cons p3779 (.cons p19079 .nil)))) (by decide +kernel)
private theorem p189997 : Nat.Prime 189997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (71, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p223 .nil)))) (by decide +kernel)
private theorem p6344759819 : Nat.Prime 6344759819 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (59, 1), (283, 1), (189997, 1)]) (.cons p2 (.cons p59 (.cons p283 (.cons p189997 .nil)))) (by decide +kernel)
private theorem row19912 : Covered 19912 19913 :=
  one (certified_pair (j:=19912) (d:=105) p6344759609 p6344759819 (by decide +kernel))
private theorem p6345396641 : Nat.Prime 6345396641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (181, 1), (19919, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p181 (.cons p19919 .nil))))) (by decide +kernel)
private theorem p12227 : Nat.Prime 12227 :=
  certified_prime (a:=2) (f:=[(2, 1), (6113, 1)]) (.cons p2 (.cons p6113 .nil)) (by decide +kernel)
private theorem p6345397283 : Nat.Prime 6345397283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (1951, 1), (12227, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1951 (.cons p12227 .nil))))) (by decide +kernel)
private theorem row19913 : Covered 19913 19914 :=
  one (certified_pair (j:=19913) (d:=321) p6345396641 p6345397283 (by decide +kernel))
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p67843 : Nat.Prime 67843 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (3769, 1)]) (.cons p2 (.cons p3 (.cons p3769 .nil))) (by decide +kernel)
private theorem p6346034221 : Nat.Prime 6346034221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1559, 1), (67843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1559 (.cons p67843 .nil))))) (by decide +kernel)
private theorem p39173051 : Nat.Prime 39173051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 2), (59, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p271 .nil))))) (by decide +kernel)
private theorem p6346034263 : Nat.Prime 6346034263 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (39173051, 1)]) (.cons p2 (.cons p3 (.cons p39173051 .nil))) (by decide +kernel)
private theorem row19914 : Covered 19914 19915 :=
  one (certified_pair (j:=19914) (d:=21) p6346034221 p6346034263 (by decide +kernel))
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p226666807 : Nat.Prime 226666807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (127, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p127 (.cons p6329 .nil))))) (by decide +kernel)
private theorem p6346670597 : Nat.Prime 6346670597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (226666807, 1)]) (.cons p2 (.cons p7 (.cons p226666807 .nil))) (by decide +kernel)
private theorem p120889 : Nat.Prime 120889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p634667251 : Nat.Prime 634667251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (120889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p120889 .nil))))) (by decide +kernel)
private theorem p6346672511 : Nat.Prime 6346672511 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (634667251, 1)]) (.cons p2 (.cons p5 (.cons p634667251 .nil))) (by decide +kernel)
private theorem row19915 : Covered 19915 19916 :=
  one (certified_pair (j:=19915) (d:=957) p6346670597 p6346672511 (by decide +kernel))
private theorem p793413587 : Nat.Prime 793413587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (911, 1), (8887, 1)]) (.cons p2 (.cons p7 (.cons p911 (.cons p8887 .nil)))) (by decide +kernel)
private theorem p6347308697 : Nat.Prime 6347308697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (793413587, 1)]) (.cons p2 (.cons p793413587 .nil)) (by decide +kernel)
private theorem p72227 : Nat.Prime 72227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p18779021 : Nat.Prime 18779021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (72227, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p72227 .nil)))) (by decide +kernel)
private theorem p6347309099 : Nat.Prime 6347309099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 2), (18779021, 1)]) (.cons p2 (.cons p13 (.cons p18779021 .nil))) (by decide +kernel)
private theorem row19916 : Covered 19916 19917 :=
  one (certified_pair (j:=19916) (d:=201) p6347308697 p6347309099 (by decide +kernel))
private theorem p6347945629 : Nat.Prime 6347945629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (599, 1), (12799, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p599 (.cons p12799 .nil))))) (by decide +kernel)
private theorem p1041329 : Nat.Prime 1041329 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (1759, 1)]) (.cons p2 (.cons p37 (.cons p1759 .nil))) (by decide +kernel)
private theorem p2082659 : Nat.Prime 2082659 :=
  certified_prime (a:=2) (f:=[(2, 1), (1041329, 1)]) (.cons p2 (.cons p1041329 .nil)) (by decide +kernel)
private theorem p4165319 : Nat.Prime 4165319 :=
  certified_prime (a:=7) (f:=[(2, 1), (2082659, 1)]) (.cons p2 (.cons p2082659 .nil)) (by decide +kernel)
private theorem p8330639 : Nat.Prime 8330639 :=
  certified_prime (a:=7) (f:=[(2, 1), (4165319, 1)]) (.cons p2 (.cons p4165319 .nil)) (by decide +kernel)
private theorem p6347946919 : Nat.Prime 6347946919 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (8330639, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p8330639 .nil)))) (by decide +kernel)
private theorem row19917 : Covered 19917 19918 :=
  one (certified_pair (j:=19917) (d:=645) p6347945629 p6347946919 (by decide +kernel))
private theorem p104693 : Nat.Prime 104693 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (3739, 1)]) (.cons p2 (.cons p7 (.cons p3739 .nil))) (by decide +kernel)
private theorem p3174291761 : Nat.Prime 3174291761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (379, 1), (104693, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p104693 .nil)))) (by decide +kernel)
private theorem p6348583523 : Nat.Prime 6348583523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3174291761, 1)]) (.cons p2 (.cons p3174291761 .nil)) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p40039 : Nat.Prime 40039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p6673 .nil))) (by decide +kernel)
private theorem p6348583841 : Nat.Prime 6348583841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (991, 1), (40039, 1)]) (.cons p2 (.cons p5 (.cons p991 (.cons p40039 .nil)))) (by decide +kernel)
private theorem row19918 : Covered 19918 19919 :=
  one (certified_pair (j:=19918) (d:=159) p6348583523 p6348583841 (by decide +kernel))
private theorem p16087 : Nat.Prime 16087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p2220007 : Nat.Prime 2220007 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (16087, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p16087 .nil)))) (by decide +kernel)
private theorem p6349220021 : Nat.Prime 6349220021 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (2220007, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p2220007 .nil))))) (by decide +kernel)
private theorem p63929 : Nat.Prime 63929 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (131, 1)]) (.cons p2 (.cons p61 (.cons p131 .nil))) (by decide +kernel)
private theorem p127859 : Nat.Prime 127859 :=
  certified_prime (a:=2) (f:=[(2, 1), (63929, 1)]) (.cons p2 (.cons p63929 .nil)) (by decide +kernel)
private theorem p6349222223 : Nat.Prime 6349222223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (3547, 1), (127859, 1)]) (.cons p2 (.cons p7 (.cons p3547 (.cons p127859 .nil)))) (by decide +kernel)
private theorem row19919 : Covered 19919 19920 :=
  one (certified_pair (j:=19919) (d:=1101) p6349220021 p6349222223 (by decide +kernel))
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p6349858327 : Nat.Prime 6349858327 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (17, 1), (139, 1), (7109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p139 (.cons p7109 .nil)))))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p6349858861 : Nat.Prime 6349858861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (47, 2), (2083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p47 (.cons p2083 .nil)))))) (by decide +kernel)
private theorem row19920 : Covered 19920 19921 :=
  one (certified_pair (j:=19920) (d:=267) p6349858327 p6349858861 (by decide +kernel))
private theorem p19937 : Nat.Prime 19937 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p89 .nil))) (by decide +kernel)
private theorem p2512063 : Nat.Prime 2512063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (19937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19937 .nil)))) (by decide +kernel)
private theorem p40193009 : Nat.Prime 40193009 :=
  certified_prime (a:=3) (f:=[(2, 4), (2512063, 1)]) (.cons p2 (.cons p2512063 .nil)) (by decide +kernel)
private theorem p6350495423 : Nat.Prime 6350495423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (79, 1), (40193009, 1)]) (.cons p2 (.cons p79 (.cons p40193009 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p6350496773 : Nat.Prime 6350496773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (223, 1), (1361, 1), (5231, 1)]) (.cons p2 (.cons p223 (.cons p1361 (.cons p5231 .nil)))) (by decide +kernel)
private theorem row19921 : Covered 19921 19922 :=
  one (certified_pair (j:=19921) (d:=675) p6350495423 p6350496773 (by decide +kernel))
private theorem p6397 : Nat.Prime 6397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6351133511 : Nat.Prime 6351133511 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (101, 1), (983, 1), (6397, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p983 (.cons p6397 .nil))))) (by decide +kernel)
private theorem p144343949 : Nat.Prime 144343949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (101, 1), (1187, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p101 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p6351133757 : Nat.Prime 6351133757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (144343949, 1)]) (.cons p2 (.cons p11 (.cons p144343949 .nil))) (by decide +kernel)
private theorem row19922 : Covered 19922 19923 :=
  one (certified_pair (j:=19922) (d:=123) p6351133511 p6351133757 (by decide +kernel))
private theorem p66164281 : Nat.Prime 66164281 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p73 (.cons p83 .nil))))))) (by decide +kernel)
private theorem p6351770977 : Nat.Prime 6351770977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (66164281, 1)]) (.cons p2 (.cons p3 (.cons p66164281 .nil))) (by decide +kernel)
private theorem p6351771427 : Nat.Prime 6351771427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (37, 1), (101, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p37 (.cons p101 (.cons p283 .nil)))))))) (by decide +kernel)
private theorem row19923 : Covered 19923 19924 :=
  one (certified_pair (j:=19923) (d:=225) p6351770977 p6351771427 (by decide +kernel))
private theorem p39857 : Nat.Prime 39857 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (53, 1)]) (.cons p2 (.cons p47 (.cons p53 .nil))) (by decide +kernel)
private theorem p6352408661 : Nat.Prime 6352408661 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (613, 1), (39857, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p613 (.cons p39857 .nil))))) (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p6352408943 : Nat.Prime 6352408943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (163, 1), (181, 1), (9787, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p181 (.cons p9787 .nil))))) (by decide +kernel)
private theorem row19924 : Covered 19924 19925 :=
  one (certified_pair (j:=19924) (d:=141) p6352408661 p6352408943 (by decide +kernel))
private theorem p130517 : Nat.Prime 130517 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (487, 1)]) (.cons p2 (.cons p67 (.cons p487 .nil))) (by decide +kernel)
private theorem p11224463 : Nat.Prime 11224463 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (130517, 1)]) (.cons p2 (.cons p43 (.cons p130517 .nil))) (by decide +kernel)
private theorem p6353046059 : Nat.Prime 6353046059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (283, 1), (11224463, 1)]) (.cons p2 (.cons p283 (.cons p11224463 .nil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p20981 : Nat.Prime 20981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p794130851 : Nat.Prime 794130851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (757, 1), (20981, 1)]) (.cons p2 (.cons p5 (.cons p757 (.cons p20981 .nil)))) (by decide +kernel)
private theorem p6353046809 : Nat.Prime 6353046809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (794130851, 1)]) (.cons p2 (.cons p794130851 .nil)) (by decide +kernel)
private theorem row19925 : Covered 19925 19926 :=
  one (certified_pair (j:=19925) (d:=375) p6353046059 p6353046809 (by decide +kernel))
private theorem p865153 : Nat.Prime 865153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p29415203 : Nat.Prime 29415203 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (865153, 1)]) (.cons p2 (.cons p17 (.cons p865153 .nil))) (by decide +kernel)
private theorem p6353683849 : Nat.Prime 6353683849 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 3), (29415203, 1)]) (.cons p2 (.cons p3 (.cons p29415203 .nil))) (by decide +kernel)
private theorem p454679 : Nat.Prime 454679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (47, 1), (691, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p691 .nil)))) (by decide +kernel)
private theorem p6353684347 : Nat.Prime 6353684347 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (137, 1), (454679, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 (.cons p454679 .nil))))) (by decide +kernel)
private theorem row19926 : Covered 19926 19927 :=
  one (certified_pair (j:=19926) (d:=249) p6353683849 p6353684347 (by decide +kernel))
private theorem p318289 : Nat.Prime 318289 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (19, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p349 .nil)))) (by decide +kernel)
private theorem p3177160799 : Nat.Prime 3177160799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (31, 1), (318289, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 (.cons p318289 .nil))))) (by decide +kernel)
private theorem p6354321599 : Nat.Prime 6354321599 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3177160799, 1)]) (.cons p2 (.cons p3177160799 .nil)) (by decide +kernel)
private theorem p173501 : Nat.Prime 173501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p347003 : Nat.Prime 347003 :=
  certified_prime (a:=2) (f:=[(2, 1), (173501, 1)]) (.cons p2 (.cons p173501 .nil)) (by decide +kernel)
private theorem p2082019 : Nat.Prime 2082019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347003, 1)]) (.cons p2 (.cons p3 (.cons p347003 .nil))) (by decide +kernel)
private theorem p6354321989 : Nat.Prime 6354321989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (109, 1), (2082019, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p2082019 .nil)))) (by decide +kernel)
private theorem row19927 : Covered 19927 19928 :=
  one (certified_pair (j:=19927) (d:=195) p6354321599 p6354321989 (by decide +kernel))
private theorem p6354958613 : Nat.Prime 6354958613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (499, 1), (641, 1), (4967, 1)]) (.cons p2 (.cons p499 (.cons p641 (.cons p4967 .nil)))) (by decide +kernel)
private theorem p6354960431 : Nat.Prime 6354960431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (13, 1), (419, 1), (2381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p419 (.cons p2381 .nil)))))) (by decide +kernel)
private theorem row19928 : Covered 19928 19929 :=
  one (certified_pair (j:=19928) (d:=909) p6354958613 p6354960431 (by decide +kernel))
private theorem p54293 : Nat.Prime 54293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p108587 : Nat.Prime 108587 :=
  certified_prime (a:=2) (f:=[(2, 1), (54293, 1)]) (.cons p2 (.cons p54293 .nil)) (by decide +kernel)
private theorem p6355597111 : Nat.Prime 6355597111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1951, 1), (108587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1951 (.cons p108587 .nil))))) (by decide +kernel)
private theorem p6355597453 : Nat.Prime 6355597453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1), (197, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p197 (.cons p2851 .nil)))))) (by decide +kernel)
private theorem row19929 : Covered 19929 19930 :=
  one (certified_pair (j:=19929) (d:=171) p6355597111 p6355597453 (by decide +kernel))
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p17551 : Nat.Prime 17551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6356235059 : Nat.Prime 6356235059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (7873, 1), (17551, 1)]) (.cons p2 (.cons p23 (.cons p7873 (.cons p17551 .nil)))) (by decide +kernel)
private theorem p718381 : Nat.Prime 718381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p307 .nil))))) (by decide +kernel)
private theorem p6356235089 : Nat.Prime 6356235089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (79, 1), (718381, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p718381 .nil)))) (by decide +kernel)
private theorem row19930 : Covered 19930 19931 :=
  one (certified_pair (j:=19930) (d:=15) p6356235059 p6356235089 (by decide +kernel))
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p746287 : Nat.Prime 746287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4289 .nil)))) (by decide +kernel)
private theorem p6356872667 : Nat.Prime 6356872667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4259, 1), (746287, 1)]) (.cons p2 (.cons p4259 (.cons p746287 .nil))) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p168029 : Nat.Prime 168029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p353 .nil)))) (by decide +kernel)
private theorem p6356873129 : Nat.Prime 6356873129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4729, 1), (168029, 1)]) (.cons p2 (.cons p4729 (.cons p168029 .nil))) (by decide +kernel)
private theorem row19931 : Covered 19931 19932 :=
  one (certified_pair (j:=19931) (d:=231) p6356872667 p6356873129 (by decide +kernel))
private theorem p49391 : Nat.Prime 49391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p449 .nil)))) (by decide +kernel)
private theorem p6357510739 : Nat.Prime 6357510739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7151, 1), (49391, 1)]) (.cons p2 (.cons p3 (.cons p7151 (.cons p49391 .nil)))) (by decide +kernel)
private theorem p6357510769 : Nat.Prime 6357510769 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (61, 1), (313, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p313 (.cons p991 .nil)))))) (by decide +kernel)
private theorem row19932 : Covered 19932 19933 :=
  one (certified_pair (j:=19932) (d:=15) p6357510739 p6357510769 (by decide +kernel))
private theorem p11969 : Nat.Prime 11969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (17, 1)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p6358148243 : Nat.Prime 6358148243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (151, 1), (1759, 1), (11969, 1)]) (.cons p2 (.cons p151 (.cons p1759 (.cons p11969 .nil)))) (by decide +kernel)
private theorem p85093 : Nat.Prime 85093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p79476863 : Nat.Prime 79476863 :=
  certified_prime (a:=5) (f:=[(2, 1), (467, 1), (85093, 1)]) (.cons p2 (.cons p467 (.cons p85093 .nil))) (by decide +kernel)
private theorem p6358149041 : Nat.Prime 6358149041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (79476863, 1)]) (.cons p2 (.cons p5 (.cons p79476863 .nil))) (by decide +kernel)
private theorem row19933 : Covered 19933 19934 :=
  one (certified_pair (j:=19933) (d:=399) p6358148243 p6358149041 (by decide +kernel))
private theorem p32777249 : Nat.Prime 32777249 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (131, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p6358786307 : Nat.Prime 6358786307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (32777249, 1)]) (.cons p2 (.cons p97 (.cons p32777249 .nil))) (by decide +kernel)
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1079957 : Nat.Prime 1079957 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (7297, 1)]) (.cons p2 (.cons p37 (.cons p7297 .nil))) (by decide +kernel)
private theorem p6358786817 : Nat.Prime 6358786817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (23, 1), (1079957, 1)]) (.cons p2 (.cons p23 (.cons p1079957 .nil))) (by decide +kernel)
private theorem row19934 : Covered 19934 19935 :=
  one (certified_pair (j:=19934) (d:=255) p6358786307 p6358786817 (by decide +kernel))
private theorem p6359424301 : Nat.Prime 6359424301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (47, 1), (149, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p149 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p1059904121 : Nat.Prime 1059904121 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (11, 1), (41, 2), (1433, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p1433 .nil))))) (by decide +kernel)
private theorem p6359424727 : Nat.Prime 6359424727 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1059904121, 1)]) (.cons p2 (.cons p3 (.cons p1059904121 .nil))) (by decide +kernel)
private theorem row19935 : Covered 19935 19936 :=
  one (certified_pair (j:=19935) (d:=213) p6359424301 p6359424727 (by decide +kernel))
private theorem p9578407 : Nat.Prime 9578407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (619, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p619 (.cons p2579 .nil)))) (by decide +kernel)
private theorem p6360062249 : Nat.Prime 6360062249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (9578407, 1)]) (.cons p2 (.cons p83 (.cons p9578407 .nil))) (by decide +kernel)
private theorem p21881 : Nat.Prime 21881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p6360062747 : Nat.Prime 6360062747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (83, 1), (103, 1), (21881, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p103 (.cons p21881 .nil))))) (by decide +kernel)
private theorem row19936 : Covered 19936 19937 :=
  one (certified_pair (j:=19936) (d:=249) p6360062249 p6360062747 (by decide +kernel))
private theorem p32297 : Nat.Prime 32297 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (367, 1)]) (.cons p2 (.cons p11 (.cons p367 .nil))) (by decide +kernel)
private theorem p72280687 : Nat.Prime 72280687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1), (32297, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p32297 .nil)))) (by decide +kernel)
private theorem p6360700457 : Nat.Prime 6360700457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (72280687, 1)]) (.cons p2 (.cons p11 (.cons p72280687 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p93581 : Nat.Prime 93581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (4679, 1)]) (.cons p2 (.cons p5 (.cons p4679 .nil))) (by decide +kernel)
private theorem p6360700571 : Nat.Prime 6360700571 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (971, 1), (93581, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p971 (.cons p93581 .nil))))) (by decide +kernel)
private theorem row19937 : Covered 19937 19938 :=
  one (certified_pair (j:=19937) (d:=57) p6360700457 p6360700571 (by decide +kernel))
private theorem p3786511 : Nat.Prime 3786511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p73 .nil))))))) (by decide +kernel)
private theorem p106022309 : Nat.Prime 106022309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3786511, 1)]) (.cons p2 (.cons p7 (.cons p3786511 .nil))) (by decide +kernel)
private theorem p6361338541 : Nat.Prime 6361338541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (106022309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p106022309 .nil)))) (by decide +kernel)
private theorem p6361338583 : Nat.Prime 6361338583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (827, 1), (7243, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p827 (.cons p7243 .nil))))) (by decide +kernel)
private theorem row19938 : Covered 19938 19939 :=
  one (certified_pair (j:=19938) (d:=21) p6361338541 p6361338583 (by decide +kernel))
private theorem p11443 : Nat.Prime 11443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p183089 : Nat.Prime 183089 :=
  certified_prime (a:=3) (f:=[(2, 4), (11443, 1)]) (.cons p2 (.cons p11443 .nil)) (by decide +kernel)
private theorem p6361976573 : Nat.Prime 6361976573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (73, 1), (183089, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p73 (.cons p183089 .nil))))) (by decide +kernel)
private theorem p115883 : Nat.Prime 115883 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (4457, 1)]) (.cons p2 (.cons p13 (.cons p4457 .nil))) (by decide +kernel)
private theorem p636197671 : Nat.Prime 636197671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (61, 1), (115883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p115883 .nil))))) (by decide +kernel)
private theorem p6361976711 : Nat.Prime 6361976711 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (636197671, 1)]) (.cons p2 (.cons p5 (.cons p636197671 .nil))) (by decide +kernel)
private theorem row19939 : Covered 19939 19940 :=
  one (certified_pair (j:=19939) (d:=69) p6361976573 p6361976711 (by decide +kernel))
private theorem p133349 : Nat.Prime 133349 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6362614187 : Nat.Prime 6362614187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23857, 1), (133349, 1)]) (.cons p2 (.cons p23857 (.cons p133349 .nil))) (by decide +kernel)
private theorem p145531 : Nat.Prime 145531 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p6362615321 : Nat.Prime 6362615321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1093, 1), (145531, 1)]) (.cons p2 (.cons p5 (.cons p1093 (.cons p145531 .nil)))) (by decide +kernel)
private theorem row19940 : Covered 19940 19941 :=
  one (certified_pair (j:=19940) (d:=567) p6362614187 p6362615321 (by decide +kernel))
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p331523 : Nat.Prime 331523 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (7207, 1)]) (.cons p2 (.cons p23 (.cons p7207 .nil))) (by decide +kernel)
private theorem p6363252463 : Nat.Prime 6363252463 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (457, 1), (331523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p457 (.cons p331523 .nil))))) (by decide +kernel)
private theorem p6907 : Nat.Prime 6907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p6363253333 : Nat.Prime 6363253333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (157, 1), (163, 1), (6907, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p163 (.cons p6907 .nil))))) (by decide +kernel)
private theorem row19941 : Covered 19941 19942 :=
  one (certified_pair (j:=19941) (d:=435) p6363252463 p6363253333 (by decide +kernel))
private theorem p45343 : Nat.Prime 45343 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p229 .nil)))) (by decide +kernel)
private theorem p6363890051 : Nat.Prime 6363890051 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (401, 1), (45343, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p401 (.cons p45343 .nil))))) (by decide +kernel)
private theorem p27109 : Nat.Prime 27109 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p49717907 : Nat.Prime 49717907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (131, 1), (27109, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p27109 .nil)))) (by decide +kernel)
private theorem p6363892097 : Nat.Prime 6363892097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (49717907, 1)]) (.cons p2 (.cons p49717907 .nil)) (by decide +kernel)
private theorem row19942 : Covered 19942 19943 :=
  one (certified_pair (j:=19942) (d:=1023) p6363890051 p6363892097 (by decide +kernel))
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p636452923 : Nat.Prime 636452923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (139, 1), (2659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p139 (.cons p2659 .nil)))))) (by decide +kernel)
private theorem p6364529231 : Nat.Prime 6364529231 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (636452923, 1)]) (.cons p2 (.cons p5 (.cons p636452923 .nil))) (by decide +kernel)
private theorem p11963401 : Nat.Prime 11963401 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (127, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p157 .nil))))) (by decide +kernel)
private theorem p6364529333 : Nat.Prime 6364529333 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (11963401, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p11963401 .nil)))) (by decide +kernel)
private theorem row19943 : Covered 19943 19944 :=
  one (certified_pair (j:=19943) (d:=51) p6364529231 p6364529333 (by decide +kernel))
private theorem p6365167327 : Nat.Prime 6365167327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (89, 1), (151, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p151 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p52837 : Nat.Prime 52837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p6365167717 : Nat.Prime 6365167717 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (10039, 1), (52837, 1)]) (.cons p2 (.cons p3 (.cons p10039 (.cons p52837 .nil)))) (by decide +kernel)
private theorem row19944 : Covered 19944 19945 :=
  one (certified_pair (j:=19944) (d:=195) p6365167327 p6365167717 (by decide +kernel))
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p3087199 : Nat.Prime 3087199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (7457, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p7457 .nil)))) (by decide +kernel)
private theorem p6365804339 : Nat.Prime 6365804339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1031, 1), (3087199, 1)]) (.cons p2 (.cons p1031 (.cons p3087199 .nil))) (by decide +kernel)
private theorem p16577623 : Nat.Prime 16577623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1), (3301, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3301 .nil)))) (by decide +kernel)
private theorem p397862953 : Nat.Prime 397862953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (16577623, 1)]) (.cons p2 (.cons p3 (.cons p16577623 .nil))) (by decide +kernel)
private theorem p6365807249 : Nat.Prime 6365807249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (397862953, 1)]) (.cons p2 (.cons p397862953 .nil)) (by decide +kernel)
private theorem row19945 : Covered 19945 19946 :=
  one (certified_pair (j:=19945) (d:=1455) p6365804339 p6365807249 (by decide +kernel))
private theorem p302329 : Nat.Prime 302329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p6366444083 : Nat.Prime 6366444083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10529, 1), (302329, 1)]) (.cons p2 (.cons p10529 (.cons p302329 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p56843251 : Nat.Prime 56843251 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 3), (19, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p3989 .nil))))) (by decide +kernel)
private theorem p6366444113 : Nat.Prime 6366444113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (56843251, 1)]) (.cons p2 (.cons p7 (.cons p56843251 .nil))) (by decide +kernel)
private theorem row19946 : Covered 19946 19947 :=
  one (certified_pair (j:=19946) (d:=15) p6366444083 p6366444113 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p6367081969 : Nat.Prime 6367081969 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (13, 1), (919, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p919 (.cons p3701 .nil))))) (by decide +kernel)
private theorem p343313 : Nat.Prime 343313 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (499, 1)]) (.cons p2 (.cons p43 (.cons p499 .nil))) (by decide +kernel)
private theorem p6367082899 : Nat.Prime 6367082899 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (281, 1), (343313, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p281 (.cons p343313 .nil))))) (by decide +kernel)
private theorem row19947 : Covered 19947 19948 :=
  one (certified_pair (j:=19947) (d:=465) p6367081969 p6367082899 (by decide +kernel))
private theorem p11243 : Nat.Prime 11243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p6367720397 : Nat.Prime 6367720397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (8329, 1), (11243, 1)]) (.cons p2 (.cons p17 (.cons p8329 (.cons p11243 .nil)))) (by decide +kernel)
private theorem p5906977 : Nat.Prime 5906977 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (37, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p6367721207 : Nat.Prime 6367721207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (5906977, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5906977 .nil)))) (by decide +kernel)
private theorem row19948 : Covered 19948 19949 :=
  one (certified_pair (j:=19948) (d:=405) p6367720397 p6367721207 (by decide +kernel))
private theorem p14215087 : Nat.Prime 14215087 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 2), (277, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p2851 .nil)))) (by decide +kernel)
private theorem p6368358977 : Nat.Prime 6368358977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (14215087, 1)]) (.cons p2 (.cons p7 (.cons p14215087 .nil))) (by decide +kernel)
private theorem p6368359427 : Nat.Prime 6368359427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (43, 1), (83, 1), (367, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p43 (.cons p83 (.cons p367 .nil))))))) (by decide +kernel)
private theorem row19949 : Covered 19949 19950 :=
  one (certified_pair (j:=19949) (d:=225) p6368358977 p6368359427 (by decide +kernel))
private theorem p212299921 : Nat.Prime 212299921 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 3), (5, 1), (7, 1), (19, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p6368997631 : Nat.Prime 6368997631 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (212299921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p212299921 .nil)))) (by decide +kernel)
private theorem p6368997637 : Nat.Prime 6368997637 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (47, 2), (283, 2)]) (.cons p2 (.cons p3 (.cons p47 (.cons p283 .nil)))) (by decide +kernel)
private theorem row19950 : Covered 19950 19951 :=
  one (certified_pair (j:=19950) (d:=3) p6368997631 p6368997637 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6369635957 : Nat.Prime 6369635957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (107, 1), (373, 1), (2347, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p373 (.cons p2347 .nil))))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p19781479 : Nat.Prime 19781479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (229, 1), (4799, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p4799 .nil)))) (by decide +kernel)
private theorem p6369636239 : Nat.Prime 6369636239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (19781479, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p19781479 .nil)))) (by decide +kernel)
private theorem row19951 : Covered 19951 19952 :=
  one (certified_pair (j:=19951) (d:=141) p6369635957 p6369636239 (by decide +kernel))
private theorem p52363 : Nat.Prime 52363 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (2909, 1)]) (.cons p2 (.cons p3 (.cons p2909 .nil))) (by decide +kernel)
private theorem p43042387 : Nat.Prime 43042387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (52363, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p52363 .nil)))) (by decide +kernel)
private theorem p6370273277 : Nat.Prime 6370273277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (43042387, 1)]) (.cons p2 (.cons p37 (.cons p43042387 .nil))) (by decide +kernel)
private theorem p162881 : Nat.Prime 162881 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p509 .nil))) (by decide +kernel)
private theorem p6370275911 : Nat.Prime 6370275911 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (3911, 1), (162881, 1)]) (.cons p2 (.cons p5 (.cons p3911 (.cons p162881 .nil)))) (by decide +kernel)
private theorem row19952 : Covered 19952 19953 :=
  one (certified_pair (j:=19952) (d:=1317) p6370273277 p6370275911 (by decide +kernel))
private theorem p5618089 : Nat.Prime 5618089 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (7, 1), (71, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p157 .nil))))) (by decide +kernel)
private theorem p6370912927 : Nat.Prime 6370912927 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (7, 1), (5618089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5618089 .nil)))) (by decide +kernel)
private theorem p4213567 : Nat.Prime 4213567 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (7, 1), (71, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p157 .nil))))) (by decide +kernel)
private theorem p530909443 : Nat.Prime 530909443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (4213567, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4213567 .nil)))) (by decide +kernel)
private theorem p6370913317 : Nat.Prime 6370913317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (530909443, 1)]) (.cons p2 (.cons p3 (.cons p530909443 .nil))) (by decide +kernel)
private theorem row19953 : Covered 19953 19954 :=
  one (certified_pair (j:=19953) (d:=195) p6370912927 p6370913317 (by decide +kernel))
private theorem p19961 : Nat.Prime 19961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p499 .nil))) (by decide +kernel)
private theorem p22755541 : Nat.Prime 22755541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (19961, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p19961 .nil))))) (by decide +kernel)
private theorem p6371551481 : Nat.Prime 6371551481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (22755541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p22755541 .nil)))) (by decide +kernel)
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p505759 : Nat.Prime 505759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (79, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p97 .nil))))) (by decide +kernel)
private theorem p6371551883 : Nat.Prime 6371551883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (6299, 1), (505759, 1)]) (.cons p2 (.cons p6299 (.cons p505759 .nil))) (by decide +kernel)
private theorem row19954 : Covered 19954 19955 :=
  one (certified_pair (j:=19954) (d:=201) p6371551481 p6371551883 (by decide +kernel))
private theorem p18310891 : Nat.Prime 18310891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (29, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p1619 .nil)))))) (by decide +kernel)
private theorem p109865347 : Nat.Prime 109865347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (18310891, 1)]) (.cons p2 (.cons p3 (.cons p18310891 .nil))) (by decide +kernel)
private theorem p6372190127 : Nat.Prime 6372190127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (109865347, 1)]) (.cons p2 (.cons p29 (.cons p109865347 .nil))) (by decide +kernel)
private theorem p25367 : Nat.Prime 25367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1153, 1)]) (.cons p2 (.cons p11 (.cons p1153 .nil))) (by decide +kernel)
private theorem p318609521 : Nat.Prime 318609521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (157, 1), (25367, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p25367 .nil)))) (by decide +kernel)
private theorem p6372190421 : Nat.Prime 6372190421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (318609521, 1)]) (.cons p2 (.cons p5 (.cons p318609521 .nil))) (by decide +kernel)
private theorem row19955 : Covered 19955 19956 :=
  one (certified_pair (j:=19955) (d:=147) p6372190127 p6372190421 (by decide +kernel))
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p169373 : Nat.Prime 169373 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (23, 1), (263, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p263 .nil)))) (by decide +kernel)
private theorem p6372828499 : Nat.Prime 6372828499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (6271, 1), (169373, 1)]) (.cons p2 (.cons p3 (.cons p6271 (.cons p169373 .nil)))) (by decide +kernel)
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p22127879 : Nat.Prime 22127879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1663, 1), (6653, 1)]) (.cons p2 (.cons p1663 (.cons p6653 .nil))) (by decide +kernel)
private theorem p44255759 : Nat.Prime 44255759 :=
  certified_prime (a:=7) (f:=[(2, 1), (22127879, 1)]) (.cons p2 (.cons p22127879 .nil)) (by decide +kernel)
private theorem p6372829297 : Nat.Prime 6372829297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (44255759, 1)]) (.cons p2 (.cons p3 (.cons p44255759 .nil))) (by decide +kernel)
private theorem row19956 : Covered 19956 19957 :=
  one (certified_pair (j:=19956) (d:=399) p6372828499 p6372829297 (by decide +kernel))
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p136999 : Nat.Prime 136999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (43, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p6373467479 : Nat.Prime 6373467479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (3323, 1), (136999, 1)]) (.cons p2 (.cons p7 (.cons p3323 (.cons p136999 .nil)))) (by decide +kernel)
private theorem p144851537 : Nat.Prime 144851537 :=
  certified_prime (a:=3) (f:=[(2, 4), (113, 2), (709, 1)]) (.cons p2 (.cons p113 (.cons p709 .nil))) (by decide +kernel)
private theorem p6373467629 : Nat.Prime 6373467629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (144851537, 1)]) (.cons p2 (.cons p11 (.cons p144851537 .nil))) (by decide +kernel)
private theorem row19957 : Covered 19957 19958 :=
  one (certified_pair (j:=19957) (d:=75) p6373467479 p6373467629 (by decide +kernel))
private theorem p28973209 : Nat.Prime 28973209 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 3), (907, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p907 .nil)))) (by decide +kernel)
private theorem p6374105981 : Nat.Prime 6374105981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (28973209, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p28973209 .nil)))) (by decide +kernel)
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p683477 : Nat.Prime 683477 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (709, 1)]) (.cons p2 (.cons p241 (.cons p709 .nil))) (by decide +kernel)
private theorem p6374106503 : Nat.Prime 6374106503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4663, 1), (683477, 1)]) (.cons p2 (.cons p4663 (.cons p683477 .nil))) (by decide +kernel)
private theorem row19958 : Covered 19958 19959 :=
  one (certified_pair (j:=19958) (d:=261) p6374105981 p6374106503 (by decide +kernel))
private theorem p6374743981 : Nat.Prime 6374743981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (17, 1), (43, 1), (73, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p43 (.cons p73 (.cons p181 .nil)))))))) (by decide +kernel)
private theorem p9433 : Nat.Prime 9433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p1062457657 : Nat.Prime 1062457657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (19, 2), (9433, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p9433 .nil))))) (by decide +kernel)
private theorem p6374745943 : Nat.Prime 6374745943 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1062457657, 1)]) (.cons p2 (.cons p3 (.cons p1062457657 .nil))) (by decide +kernel)
private theorem row19959 : Covered 19959 19960 :=
  one (certified_pair (j:=19959) (d:=981) p6374743981 p6374745943 (by decide +kernel))
private theorem p796922953 : Nat.Prime 796922953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (31, 1), (6653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 (.cons p6653 .nil)))))) (by decide +kernel)
private theorem p3187691813 : Nat.Prime 3187691813 :=
  certified_prime (a:=2) (f:=[(2, 2), (796922953, 1)]) (.cons p2 (.cons p796922953 .nil)) (by decide +kernel)
private theorem p6375383627 : Nat.Prime 6375383627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3187691813, 1)]) (.cons p2 (.cons p3187691813 .nil)) (by decide +kernel)
private theorem p14437 : Nat.Prime 14437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p1385953 : Nat.Prime 1385953 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (14437, 1)]) (.cons p2 (.cons p3 (.cons p14437 .nil))) (by decide +kernel)
private theorem p6375383801 : Nat.Prime 6375383801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (23, 1), (1385953, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1385953 .nil)))) (by decide +kernel)
private theorem row19960 : Covered 19960 19961 :=
  one (certified_pair (j:=19960) (d:=87) p6375383627 p6375383801 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p549089 : Nat.Prime 549089 :=
  certified_prime (a:=3) (f:=[(2, 5), (17159, 1)]) (.cons p2 (.cons p17159 .nil)) (by decide +kernel)
private theorem p6376021469 : Nat.Prime 6376021469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2903, 1), (549089, 1)]) (.cons p2 (.cons p2903 (.cons p549089 .nil))) (by decide +kernel)
private theorem p1679669 : Nat.Prime 1679669 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (1453, 1)]) (.cons p2 (.cons p17 (.cons p1453 .nil))) (by decide +kernel)
private theorem p3188011763 : Nat.Prime 3188011763 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (73, 1), (1679669, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p1679669 .nil)))) (by decide +kernel)
private theorem p6376023527 : Nat.Prime 6376023527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3188011763, 1)]) (.cons p2 (.cons p3188011763 .nil)) (by decide +kernel)
private theorem row19961 : Covered 19961 19962 :=
  one (certified_pair (j:=19961) (d:=1029) p6376021469 p6376023527 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p2001463 : Nat.Prime 2001463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (4019, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p4019 .nil)))) (by decide +kernel)
private theorem p6376661119 : Nat.Prime 6376661119 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (59, 1), (2001463, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p2001463 .nil)))) (by decide +kernel)
private theorem p42433 : Nat.Prime 42433 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6376661509 : Nat.Prime 6376661509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1789, 1), (42433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1789 (.cons p42433 .nil))))) (by decide +kernel)
private theorem row19962 : Covered 19962 19963 :=
  one (certified_pair (j:=19962) (d:=195) p6376661119 p6376661509 (by decide +kernel))
private theorem p106288333 : Nat.Prime 106288333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (97, 1), (127, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p127 (.cons p719 .nil))))) (by decide +kernel)
private theorem p637729999 : Nat.Prime 637729999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (106288333, 1)]) (.cons p2 (.cons p3 (.cons p106288333 .nil))) (by decide +kernel)
private theorem p6377299991 : Nat.Prime 6377299991 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (637729999, 1)]) (.cons p2 (.cons p5 (.cons p637729999 .nil))) (by decide +kernel)
private theorem p4228979 : Nat.Prime 4228979 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (311, 1), (523, 1)]) (.cons p2 (.cons p13 (.cons p311 (.cons p523 .nil)))) (by decide +kernel)
private theorem p6377300333 : Nat.Prime 6377300333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (4228979, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p4228979 .nil)))) (by decide +kernel)
private theorem row19963 : Covered 19963 19964 :=
  one (certified_pair (j:=19963) (d:=171) p6377299991 p6377300333 (by decide +kernel))
private theorem p19477 : Nat.Prime 19477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p6377938421 : Nat.Prime 6377938421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (2339, 1), (19477, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2339 (.cons p19477 .nil))))) (by decide +kernel)
private theorem p41263 : Nat.Prime 41263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p22942229 : Nat.Prime 22942229 :=
  certified_prime (a:=3) (f:=[(2, 2), (139, 1), (41263, 1)]) (.cons p2 (.cons p139 (.cons p41263 .nil))) (by decide +kernel)
private theorem p6377939663 : Nat.Prime 6377939663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (139, 1), (22942229, 1)]) (.cons p2 (.cons p139 (.cons p22942229 .nil))) (by decide +kernel)
private theorem row19964 : Covered 19964 19965 :=
  one (certified_pair (j:=19964) (d:=621) p6377938421 p6377939663 (by decide +kernel))
private theorem p440753 : Nat.Prime 440753 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 2), (163, 1)]) (.cons p2 (.cons p13 (.cons p163 .nil))) (by decide +kernel)
private theorem p6378577417 : Nat.Prime 6378577417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (67, 1), (440753, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p440753 .nil)))) (by decide +kernel)
private theorem p65381 : Nat.Prime 65381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p467 .nil)))) (by decide +kernel)
private theorem p784573 : Nat.Prime 784573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (65381, 1)]) (.cons p2 (.cons p3 (.cons p65381 .nil))) (by decide +kernel)
private theorem p6378578491 : Nat.Prime 6378578491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (271, 1), (784573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 (.cons p784573 .nil))))) (by decide +kernel)
private theorem row19965 : Covered 19965 19966 :=
  one (certified_pair (j:=19965) (d:=537) p6378577417 p6378578491 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p6379216643 : Nat.Prime 6379216643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (61, 1), (691, 1), (2441, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p691 (.cons p2441 .nil))))) (by decide +kernel)
private theorem p6379217153 : Nat.Prime 6379217153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (7, 1), (11, 1), (109, 1), (2969, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p109 (.cons p2969 .nil))))) (by decide +kernel)
private theorem row19966 : Covered 19966 19967 :=
  one (certified_pair (j:=19966) (d:=255) p6379216643 p6379217153 (by decide +kernel))
private theorem p4253237 : Nat.Prime 4253237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (263, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p263 (.cons p311 .nil)))) (by decide +kernel)
private theorem p25519423 : Nat.Prime 25519423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4253237, 1)]) (.cons p2 (.cons p3 (.cons p4253237 .nil))) (by decide +kernel)
private theorem p6379855751 : Nat.Prime 6379855751 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 3), (25519423, 1)]) (.cons p2 (.cons p5 (.cons p25519423 .nil))) (by decide +kernel)
private theorem p220177 : Nat.Prime 220177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p880709 : Nat.Prime 880709 :=
  certified_prime (a:=2) (f:=[(2, 2), (220177, 1)]) (.cons p2 (.cons p220177 .nil)) (by decide +kernel)
private theorem p6379855997 : Nat.Prime 6379855997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1811, 1), (880709, 1)]) (.cons p2 (.cons p1811 (.cons p880709 .nil))) (by decide +kernel)
private theorem row19967 : Covered 19967 19968 :=
  one (certified_pair (j:=19967) (d:=123) p6379855751 p6379855997 (by decide +kernel))

theorem block19456 : Covered 19456 19968 :=
  (join (join (join (join (join (join (join (join (join row19456 row19457) (join row19458 row19459)) (join (join row19460 row19461) (join row19462 row19463))) (join (join (join row19464 row19465) (join row19466 row19467)) (join (join row19468 row19469) (join row19470 row19471)))) (join (join (join (join row19472 row19473) (join row19474 row19475)) (join (join row19476 row19477) (join row19478 row19479))) (join (join (join row19480 row19481) (join row19482 row19483)) (join (join row19484 row19485) (join row19486 row19487))))) (join (join (join (join (join row19488 row19489) (join row19490 row19491)) (join (join row19492 row19493) (join row19494 row19495))) (join (join (join row19496 row19497) (join row19498 row19499)) (join (join row19500 row19501) (join row19502 row19503)))) (join (join (join (join row19504 row19505) (join row19506 row19507)) (join (join row19508 row19509) (join row19510 row19511))) (join (join (join row19512 row19513) (join row19514 row19515)) (join (join row19516 row19517) (join row19518 row19519)))))) (join (join (join (join (join (join row19520 row19521) (join row19522 row19523)) (join (join row19524 row19525) (join row19526 row19527))) (join (join (join row19528 row19529) (join row19530 row19531)) (join (join row19532 row19533) (join row19534 row19535)))) (join (join (join (join row19536 row19537) (join row19538 row19539)) (join (join row19540 row19541) (join row19542 row19543))) (join (join (join row19544 row19545) (join row19546 row19547)) (join (join row19548 row19549) (join row19550 row19551))))) (join (join (join (join (join row19552 row19553) (join row19554 row19555)) (join (join row19556 row19557) (join row19558 row19559))) (join (join (join row19560 row19561) (join row19562 row19563)) (join (join row19564 row19565) (join row19566 row19567)))) (join (join (join (join row19568 row19569) (join row19570 row19571)) (join (join row19572 row19573) (join row19574 row19575))) (join (join (join row19576 row19577) (join row19578 row19579)) (join (join row19580 row19581) (join row19582 row19583))))))) (join (join (join (join (join (join (join row19584 row19585) (join row19586 row19587)) (join (join row19588 row19589) (join row19590 row19591))) (join (join (join row19592 row19593) (join row19594 row19595)) (join (join row19596 row19597) (join row19598 row19599)))) (join (join (join (join row19600 row19601) (join row19602 row19603)) (join (join row19604 row19605) (join row19606 row19607))) (join (join (join row19608 row19609) (join row19610 row19611)) (join (join row19612 row19613) (join row19614 row19615))))) (join (join (join (join (join row19616 row19617) (join row19618 row19619)) (join (join row19620 row19621) (join row19622 row19623))) (join (join (join row19624 row19625) (join row19626 row19627)) (join (join row19628 row19629) (join row19630 row19631)))) (join (join (join (join row19632 row19633) (join row19634 row19635)) (join (join row19636 row19637) (join row19638 row19639))) (join (join (join row19640 row19641) (join row19642 row19643)) (join (join row19644 row19645) (join row19646 row19647)))))) (join (join (join (join (join (join row19648 row19649) (join row19650 row19651)) (join (join row19652 row19653) (join row19654 row19655))) (join (join (join row19656 row19657) (join row19658 row19659)) (join (join row19660 row19661) (join row19662 row19663)))) (join (join (join (join row19664 row19665) (join row19666 row19667)) (join (join row19668 row19669) (join row19670 row19671))) (join (join (join row19672 row19673) (join row19674 row19675)) (join (join row19676 row19677) (join row19678 row19679))))) (join (join (join (join (join row19680 row19681) (join row19682 row19683)) (join (join row19684 row19685) (join row19686 row19687))) (join (join (join row19688 row19689) (join row19690 row19691)) (join (join row19692 row19693) (join row19694 row19695)))) (join (join (join (join row19696 row19697) (join row19698 row19699)) (join (join row19700 row19701) (join row19702 row19703))) (join (join (join row19704 row19705) (join row19706 row19707)) (join (join row19708 row19709) (join row19710 row19711)))))))) (join (join (join (join (join (join (join (join row19712 row19713) (join row19714 row19715)) (join (join row19716 row19717) (join row19718 row19719))) (join (join (join row19720 row19721) (join row19722 row19723)) (join (join row19724 row19725) (join row19726 row19727)))) (join (join (join (join row19728 row19729) (join row19730 row19731)) (join (join row19732 row19733) (join row19734 row19735))) (join (join (join row19736 row19737) (join row19738 row19739)) (join (join row19740 row19741) (join row19742 row19743))))) (join (join (join (join (join row19744 row19745) (join row19746 row19747)) (join (join row19748 row19749) (join row19750 row19751))) (join (join (join row19752 row19753) (join row19754 row19755)) (join (join row19756 row19757) (join row19758 row19759)))) (join (join (join (join row19760 row19761) (join row19762 row19763)) (join (join row19764 row19765) (join row19766 row19767))) (join (join (join row19768 row19769) (join row19770 row19771)) (join (join row19772 row19773) (join row19774 row19775)))))) (join (join (join (join (join (join row19776 row19777) (join row19778 row19779)) (join (join row19780 row19781) (join row19782 row19783))) (join (join (join row19784 row19785) (join row19786 row19787)) (join (join row19788 row19789) (join row19790 row19791)))) (join (join (join (join row19792 row19793) (join row19794 row19795)) (join (join row19796 row19797) (join row19798 row19799))) (join (join (join row19800 row19801) (join row19802 row19803)) (join (join row19804 row19805) (join row19806 row19807))))) (join (join (join (join (join row19808 row19809) (join row19810 row19811)) (join (join row19812 row19813) (join row19814 row19815))) (join (join (join row19816 row19817) (join row19818 row19819)) (join (join row19820 row19821) (join row19822 row19823)))) (join (join (join (join row19824 row19825) (join row19826 row19827)) (join (join row19828 row19829) (join row19830 row19831))) (join (join (join row19832 row19833) (join row19834 row19835)) (join (join row19836 row19837) (join row19838 row19839))))))) (join (join (join (join (join (join (join row19840 row19841) (join row19842 row19843)) (join (join row19844 row19845) (join row19846 row19847))) (join (join (join row19848 row19849) (join row19850 row19851)) (join (join row19852 row19853) (join row19854 row19855)))) (join (join (join (join row19856 row19857) (join row19858 row19859)) (join (join row19860 row19861) (join row19862 row19863))) (join (join (join row19864 row19865) (join row19866 row19867)) (join (join row19868 row19869) (join row19870 row19871))))) (join (join (join (join (join row19872 row19873) (join row19874 row19875)) (join (join row19876 row19877) (join row19878 row19879))) (join (join (join row19880 row19881) (join row19882 row19883)) (join (join row19884 row19885) (join row19886 row19887)))) (join (join (join (join row19888 row19889) (join row19890 row19891)) (join (join row19892 row19893) (join row19894 row19895))) (join (join (join row19896 row19897) (join row19898 row19899)) (join (join row19900 row19901) (join row19902 row19903)))))) (join (join (join (join (join (join row19904 row19905) (join row19906 row19907)) (join (join row19908 row19909) (join row19910 row19911))) (join (join (join row19912 row19913) (join row19914 row19915)) (join (join row19916 row19917) (join row19918 row19919)))) (join (join (join (join row19920 row19921) (join row19922 row19923)) (join (join row19924 row19925) (join row19926 row19927))) (join (join (join row19928 row19929) (join row19930 row19931)) (join (join row19932 row19933) (join row19934 row19935))))) (join (join (join (join (join row19936 row19937) (join row19938 row19939)) (join (join row19940 row19941) (join row19942 row19943))) (join (join (join row19944 row19945) (join row19946 row19947)) (join (join row19948 row19949) (join row19950 row19951)))) (join (join (join (join row19952 row19953) (join row19954 row19955)) (join (join row19956 row19957) (join row19958 row19959))) (join (join (join row19960 row19961) (join row19962 row19963)) (join (join row19964 row19965) (join row19966 row19967)))))))))

end Erdos470PrimePairs.Finite
